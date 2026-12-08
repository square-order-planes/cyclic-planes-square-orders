#!/usr/bin/env bash
# Build and audit the Lean formalization inside a checkout of google-deepmind/formal-conjectures
# at the commit in BASE_COMMIT.txt.  Usage:  ./build.sh [checkout-directory]
# Requires git and elan (https://github.com/leanprover/elan). Downloads about 5 GB of Mathlib build files.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
BASE="$(tr -d '[:space:]' < "$HERE/BASE_COMMIT.txt")"
WORK="${1:-$HERE/_build/formal-conjectures}"
if [ ! -d "$WORK/.git" ]; then
  git clone https://github.com/google-deepmind/formal-conjectures.git "$WORK"
fi
cd "$WORK"
git checkout --quiet "$BASE"
cp "$HERE"/FormalConjectures/ErdosProblems/Scratch329.lean \
   "$HERE"/FormalConjectures/ErdosProblems/ScratchSize4.lean \
   "$HERE"/FormalConjectures/ErdosProblems/SquareOrderPlanes.lean \
   "$HERE"/FormalConjectures/ErdosProblems/SquareOrderSignRigidity.lean \
   "$HERE"/FormalConjectures/ErdosProblems/SquareOrderTwoPrimeEquiv.lean \
   "$HERE"/FormalConjectures/ErdosProblems/SquareOrderPrimeEquiv.lean \
   FormalConjectures/ErdosProblems/
cp "$HERE"/AxiomCheckSquares.lean "$HERE"/AxiomAudit.lean .
lake exe cache get
lake --wfail build FormalConjectures.ErdosProblems.SquareOrderPlanes \
  FormalConjectures.ErdosProblems.SquareOrderSignRigidity \
  FormalConjectures.ErdosProblems.SquareOrderTwoPrimeEquiv \
  FormalConjectures.ErdosProblems.SquareOrderPrimeEquiv
lake env lean AxiomCheckSquares.lean
lake env lean AxiomAudit.lean
