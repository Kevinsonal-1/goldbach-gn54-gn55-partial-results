param([ValidateSet(18,34,35)][int]$k)
$ErrorActionPreference = 'Stop'
Add-Type -CompilerOptions '/optimize' -Path (Join-Path $PSScriptRoot 'Endpoints.cs')
[Endpoints]::Emit($k)
