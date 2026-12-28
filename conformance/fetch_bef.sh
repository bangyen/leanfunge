#!/bin/bash

# Download and compile bef, the Befunge-93 reference interpreter by Chris
# Pressey (BSD-style license), at a pinned commit. It is not kept in this
# repository.
#
# Usage: conformance/fetch_bef.sh DIRECTORY   (creates DIRECTORY/bef)

set -euo pipefail

COMMIT=8fe4065c0415b6f6fa6f699798fa9b64737aadc1 # rel_2_25
SHA256=2351c988739bfb15b6bed5b27b1a982f2d0ddbc7350ef639ecdab4e7a3f9380c

directory="${1:?usage: fetch_bef.sh DIRECTORY}"
mkdir -p "$directory"
curl -fsSL --retry 3 -o "$directory/bef.c" \
    "https://raw.githubusercontent.com/catseye/Befunge-93/$COMMIT/src/bef.c"
echo "$SHA256  $directory/bef.c" | shasum -a 256 -c -

# -fsigned-char makes `~` return -1 at end of input on every architecture.
"${CC:-cc}" -std=c99 -D_POSIX_C_SOURCE=200809L -O1 -w -fsigned-char \
    -o "$directory/bef" "$directory/bef.c"
