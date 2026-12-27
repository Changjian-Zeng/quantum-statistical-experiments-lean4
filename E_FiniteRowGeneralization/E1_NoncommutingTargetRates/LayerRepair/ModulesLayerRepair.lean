import LayerRepair
open Lean in
run_cmd do
  let env ← getEnv
  let mods : Array String := #["BranchRepair", "CrossBranch", "CrossTransfer", "FlagPreparation", "GrowthSeed", "LayerCenter", "LayerCompatibility", "LayerConstant", "LayerGain", "LayerLimit", "LayerNeighborhood", "LayerPreparation", "LayerRange", "LayerSlope", "LayerTransfer", "LayerReturn", "LayerWitness", "LineRate", "MixtureBranch", "ReserveEmission", "ReserveGroups", "ReserveGrowth", "ReserveWords", "SupportLetter", "SourceProjection"]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if mods.contains mod.toString then
        if ci.isAxiom then throwError "Primitive declaration"
        let ax ← collectAxioms n
        for a in ax do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected dependency {a} in {n}"
        IO.println s!"{mod} | {n} | {ax}"
        count := count + 1
  if count == 0 then throwError "Empty set"
  IO.println s!"Checked {count} declarations"
