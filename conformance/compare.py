#!/usr/bin/env python3
"""Compare the `befunge` executable with bef, the reference interpreter.

    lake build befunge
    conformance/fetch_bef.sh /tmp/bef
    conformance/compare.py --bef /tmp/bef/bef

Three groups of programs are run through both interpreters:

* AGREE: programs whose output has to match.
* DIFFER: the documented differences. Both outputs are pinned, so a change on
  either side is noticed.
* Random programs, generated from --seed. They avoid the documented differences.

Outputs are compared without spaces, because bef prints a space after every
integer and LeanFunge does not.
"""

import argparse
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
TIMEOUT = 5
FUZZ_INPUT = "5\n" * 200

# (name, program, input)
AGREE = [
    ("hello world", '"!dlroW olleH",,,,,,,,,,,,@', ""),
    ("digits", "0.1.2.3.4.5.6.7.8.9.@", ""),
    ("arithmetic", "92+.92-.92*.92/.92%.29-.@", ""),
    ("comparison", "12`.21`.11`.0!.5!.01-!.@", ""),
    ("stack operations", "12\\..5:..12$.@", ""),
    ("empty stack: pop and print", ".$.@", ""),
    ("empty stack: arithmetic", "+.$-.$*.$5+.$5-.$5`.@", ""),
    ("empty stack: duplicate, swap, not", ":..$$\\..$$3\\..$$!.@", ""),
    ("string mode", '"~&@#v"......@', ""),
    ("string mode keeps spaces", '"a  b",,,,@', ""),
    ("empty string", '"".@', ""),
    ("unknown characters do nothing", "1 abcxyz A{}[]() .@", ""),
    ("bridge", "1#2.@", ""),
    ("bridge over the right edge", "#@1." + " " * 75 + "#", ""),
    ("bridge over the left edge", " v\n#<" + " " * 74 + "@.7@", ""),
    ("horizontal wrap", "<@.7", ""),
    ("vertical wrap up", "^\n@\n.\n7", ""),
    ("string mode across the edge", '    v\ncba"<' + " " * 68 + '@,,,,"d', ""),
    ("vertical moves", "v\n>12v @\n   >.^", ""),
    ("horizontal branch", "v @.1<\n>0#v_ 2.@\n   >1 #^_", ""),
    ("vertical branch down", "0v\n |\n 1\n .\n @", ""),
    ("vertical branch up", "v @\n  .\n>1|", ""),
    ("get", "00g.40g.@", ""),
    ("get beyond the source reads a space", "98*7g.98*3g.@", ""),
    ("put then get", '"A"52p52g,@', ""),
    ("put at the far corner", '"Z"89*7+46*p89*7+46*g,@', ""),
    ("put an instruction and run it", ">88*80p", ""),
    ("read integers", "&&+.@", "12 30"),
    ("read integers on separate lines", "&&-.@", "12\n\n \t30\n"),
    ("read a negative integer", "&.@", "-42\n"),
    ("read characters", "~,~,~,@", "a b"),
    ("character after an integer", "&.~.@", "7\nx"),
    ("integer then text", "&.~,@", "7x"),
    ("countdown", "9>:.1-:v\n ^    _@", ""),
    ("factorial", "&>:1-:v v *_$.@\n ^    _$>\\:^", "7"),
    ("verified factorial", "&>:  v v *_$.@\n ^-1:_!>\\:^", "20"),
    ("verified decimal", "&>:55+%68*+\\55+/:v\n ^               _$>:#,_@", "1114112"),
    ("verified decimal of zero", "&>:55+%68*+\\55+/:v\n ^               _$>:#,_@", "0"),
    ("verified factorial of zero", "&>:  v v *_$.@\n ^-1:_!>\\:^", "0"),
    ("quine", "01->1# +# :# 0# g# ,# :# 5# 8# *# 4# +# -# _@", ""),
]

# (name, program, input, LeanFunge's output, bef's output)
DIFFER = [
    ("negative division rounds down", "07-2/.@", "", "-4", "-3"),
    ("negative remainder", "07-2%.@", "", "1", "-1"),
    ("division by zero", "70/.@", "5", "0", "Whatdoyouwant7/0tobe?5"),
    ("get at a negative coordinate wraps", "01-0g.@", "", "32", "0"),
    ("get past the right edge wraps", "99*1-0g.@", "", "57", "0"),
    ("put past the right edge wraps", "599*1-0p00g.@", "", "5", "53"),
    ("integer at end of input", "&.@", "", "0", "-1"),
    ("integer on a non-number", "&.@", "x", "0", "-1"),
    ("character at end of input", "~.@", "", "0", "-1"),
    ("integers are unbounded", "2>:*:*:*:*:*:*:*.@", "", str(2**128), "0"),
    ("lines longer than 80 characters", "#@1." + " " * 75 + "# 2.@", "", "12", "1"),
]


def straight_line(rng):
    """A one-row program: every instruction is reached once, so values stay far
    below 64 bits."""
    code = ""
    multiplications = 0
    while len(code) < 52:  # at most 75 columns in all, as bef cuts lines at 80
        kind = rng.randrange(8)
        if kind <= 1:
            code += str(rng.randrange(10))
        elif kind == 2:
            code += rng.choice("+-`!:\\$. ")
        elif kind == 3 and multiplications < 3:
            code += "*"
            multiplications += 1
        elif kind == 4:
            code += f"{rng.randrange(10)}{rng.randrange(1, 10)}{rng.choice('/%')}"
        elif kind == 5:
            text = "".join(rng.choice("abXY@v<^ 19+") for _ in range(rng.randrange(4)))
            code += f'"{text}"'
        elif kind == 6:
            # Rows 1-9 are otherwise blank, so the write cannot redirect the run.
            x, y, value = rng.randrange(10), rng.randrange(1, 10), rng.randrange(4, 10)
            code += f"{value}8*{x}{y}p{x}{y}g"
        else:
            code += f"#{rng.randrange(10)}"
    return code + " " + "." * 12 + "@"


def wandering(rng):
    """A small grid that sends the pointer in every direction. Most of these do
    not halt soon; only those that do within `max_steps` are compared."""
    cells = "0123456789" + "><^v" * 3 + "_|" * 3 + "+-`!:\\$.#~&" + '"' + "@@@" + " " * 12
    width, height = rng.randrange(2, 14), rng.randrange(2, 9)
    rows = ["".join(rng.choice(cells) for _ in range(width)) for _ in range(height)]
    return "\n".join(rows)


def run(command, program, stdin):
    """Run one interpreter, returning (exit code or None on timeout, output)."""
    # bef keeps the file name in a 128-byte buffer, so give it a short one.
    with tempfile.TemporaryDirectory() as directory:
        pathlib.Path(directory, "case.bf").write_text(program + "\n")
        try:
            result = subprocess.run(
                [*command, "case.bf"], input=stdin.encode(), cwd=directory,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return None, ""
    return result.returncode, result.stdout.decode("latin-1").replace(" ", "")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bef", required=True, help="path to the bef executable")
    parser.add_argument("--befunge", default=ROOT / ".lake/build/bin/befunge",
                        help="path to the befunge executable")
    parser.add_argument("--random", type=int, default=1000, metavar="N",
                        help="number of random programs of each kind")
    parser.add_argument("--seed", type=int, default=93, help="seed for random programs")
    args = parser.parse_args()
    befunge = [os.path.abspath(args.befunge), "--seed", "0", "--max-steps"]
    bef = [os.path.abspath(args.bef), "-q"]

    def compare(name, program, stdin, max_steps, expected=None, may_skip=False):
        """Return "ok", "skipped", or a description of the mismatch."""
        ours = run([*befunge, str(max_steps)], program, stdin)
        if may_skip and ours[0] == 2:
            return "skipped"
        reference = run(bef, program, stdin)
        wanted = expected or (reference[1], ours[1])
        if ours == (0, wanted[0]) and reference == (0, wanted[1]):
            return "ok"
        return (f"MISMATCH: {name}\n{program}\n"
                f"  befunge: exit {ours[0]}, {ours[1][:80]!r}\n"
                f"  bef:     exit {reference[0]}, {reference[1][:80]!r}\n"
                + (f"  wanted:  {wanted[0]!r} and {wanted[1]!r}\n" if expected else ""))

    rng = random.Random(args.seed)
    groups = {
        "agree": [(name, program, stdin, 100000) for name, program, stdin in AGREE],
        "documented differences": [
            (name, program, stdin, 100000, (ours, reference))
            for name, program, stdin, ours, reference in DIFFER],
        "random straight-line": [
            (f"straight line {i}", straight_line(rng), FUZZ_INPUT, 100000)
            for i in range(args.random)],
        # 100 steps are too few to overflow bef's 64-bit integers without `*`.
        "random wandering": [
            (f"wandering {i}", wandering(rng), FUZZ_INPUT, 100, None, True)
            for i in range(args.random)],
    }
    failed = False
    with concurrent.futures.ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        for group, cases in groups.items():
            results = list(pool.map(lambda case: compare(*case), cases))
            mismatches = [r for r in results if r not in ("ok", "skipped")]
            skipped = results.count("skipped")
            print(f"{group}: {results.count('ok')} ok, {len(mismatches)} mismatched"
                  + (f", {skipped} skipped (did not halt)" if skipped else ""))
            for mismatch in mismatches[:10]:
                print(mismatch)
            # A generator that stops producing halting programs tests nothing.
            failed |= bool(mismatches) or (len(cases) > 0 and results.count("ok") == 0)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
