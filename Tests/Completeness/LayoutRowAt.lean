/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutRouting

/-!
# Block Lookup at Any Column Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge
open LeanFunge.Completeness

/-- A cell beyond the first block's body is a space. -/
example : (playfieldOf ['1'] layoutProgram).get 7 4 = ' ' :=
  playfield_row_at layoutProgram 0 (by decide) 6 0 (by decide) (by decide)

end LeanFunge.Tests
