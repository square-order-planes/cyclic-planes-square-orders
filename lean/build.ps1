# Build and audit the Lean formalization inside a checkout of google-deepmind/formal-conjectures
# at the commit in BASE_COMMIT.txt.  Usage:  .\build.ps1 [-Work C:\fc]
# Requires git and elan. Downloads about 5 GB of Mathlib build files.
# Keep -Work SHORT: some Mathlib build paths exceed the 260-character Windows path limit otherwise.
param([string]$Work = "$HOME\fc-square-orders")
$ErrorActionPreference = "Stop"
$Here = Split-Path -Parent $MyInvocation.MyCommand.Path
$Base = (Get-Content "$Here\BASE_COMMIT.txt" -Raw).Trim()
if (-not (Test-Path "$Work\.git")) { git clone https://github.com/google-deepmind/formal-conjectures.git $Work }
Set-Location $Work
git checkout --quiet $Base
foreach ($f in "Scratch329", "ScratchSize4", "SquareOrderPlanes", "SquareOrderSignRigidity", "SquareOrderTwoPrimeEquiv", "SquareOrderPrimeEquiv") {
  Copy-Item "$Here\FormalConjectures\ErdosProblems\$f.lean" "FormalConjectures\ErdosProblems\" -Force
}
Copy-Item "$Here\AxiomCheckSquares.lean", "$Here\AxiomAudit.lean" . -Force
lake exe cache get;  if ($LASTEXITCODE) { exit $LASTEXITCODE }
lake --wfail build FormalConjectures.ErdosProblems.SquareOrderPlanes FormalConjectures.ErdosProblems.SquareOrderSignRigidity FormalConjectures.ErdosProblems.SquareOrderTwoPrimeEquiv FormalConjectures.ErdosProblems.SquareOrderPrimeEquiv;  if ($LASTEXITCODE) { exit $LASTEXITCODE }
lake env lean AxiomCheckSquares.lean;  if ($LASTEXITCODE) { exit $LASTEXITCODE }
lake env lean AxiomAudit.lean
