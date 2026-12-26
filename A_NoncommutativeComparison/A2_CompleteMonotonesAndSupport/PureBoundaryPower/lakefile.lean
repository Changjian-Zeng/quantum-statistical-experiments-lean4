import Lake
open Lake DSL

package PureBoundaryPower

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib PureBoundaryPower

@[default_target]
lean_lib PureBoundaryPowerMaster where
  roots := #[`PureBoundaryPower.PureBoundaryPowerMaster]
