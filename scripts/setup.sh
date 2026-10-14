#!/usr/bin/env bash
# Prepare the build directory, fetch mathlib's prebuilt files, and build.
#
# `.lake/` holds the fetched packages and all build output, about 8 GB, most of it
# mathlib's compiled .olean files.  It is derived from lean-toolchain and
# lake-manifest.json, so it is gitignored.  When the repository sits inside Dropbox,
# `.lake/` must also be marked as ignored by Dropbox *before* anything is written to it,
# or Dropbox starts uploading several gigabytes.  This script does that first, so it is
# the safe way to (re)create `.lake/`, including after an `rm -rf .lake`.
#
# Run from the repository root:  bash scripts/setup.sh
set -euo pipefail
cd "$(dirname "$0")/.."

mkdir -p .lake
if command -v xattr >/dev/null 2>&1; then
  # The first flag is Dropbox's own; the second is the one honoured when Dropbox runs on
  # macOS File Provider (a Dropbox folder under ~/Library/CloudStorage).
  xattr -w com.dropbox.ignored 1 .lake
  xattr -w 'com.apple.fileprovider.ignore#P' 1 .lake
fi

# Palomar's source requirements (a `module` header in every .lean file, at most 10,000
# lines each), checked without running any Lean code.
python3 scripts/check-lean-sources.py

lake exe cache get
lake build
