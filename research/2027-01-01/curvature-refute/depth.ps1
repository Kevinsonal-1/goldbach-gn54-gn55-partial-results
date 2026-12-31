$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'DepthCheck.cs') -CompilerOptions '/optimize'
[DepthCheck]::Check($PSScriptRoot)
