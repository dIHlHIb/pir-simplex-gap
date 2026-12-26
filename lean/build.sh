#!/bin/sh
# Checks the whole development with Lean 4.19.0 (core library only, no Mathlib).
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program;
# LEAN is a command and may contain arguments, so its path must not contain spaces)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/Pir
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by|extern' Pir/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in ${MODULES:-Basic Defs Fourier Bonami KKL Count Lower Direction LowerMain Construct Tribes Upper Dist Main Audit}; do
  echo "$m"
  $LEAN -o "build/Pir/$m.olean" "Pir/$m.lean"
done
echo "all files checked"
