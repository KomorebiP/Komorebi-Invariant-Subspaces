# Author: Komorebi P.
# Compatibility wrapper. The portable driver checks the complete endpoint suite.
param(
    [Parameter(Mandatory)] [string] $OutputDir,
    [string] $LinProject = (Get-Location).Path,
    [switch] $IncludeSignedProof,
    [switch] $IncludeAtomicEndpoints
)
$ErrorActionPreference = 'Stop'
$release = Split-Path -Parent $PSScriptRoot
$driver = Join-Path $release 'scripts/replay_lean.py'
& python $driver atomic --lin-project $LinProject --output $OutputDir
if ($LASTEXITCODE -ne 0) {
    throw "Pinned atomic replay failed with exit code $LASTEXITCODE"
}
