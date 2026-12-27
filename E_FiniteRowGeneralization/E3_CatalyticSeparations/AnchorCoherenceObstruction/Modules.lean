import AnchorCoherenceObstruction
open Lean in
run_cmd do
  let env ← getEnv
  let mods : Array String := #["Stationary", "Domain", "Whitening", "Support", "Restrict", "AnchorCoherenceObstruction.Blocks", "Harmonic", "Columns", "Reduction", "AnchorCoherenceObstruction.Obstruction", "Example", "AnchorCoherenceObstruction"]
  let mut count := 0
  let mut seen : Array String := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!.toString
      if mods.contains m then
        if ci.isAxiom then throwError "Primitive declaration {n}"
        if ci.isUnsafe then throwError "Unsafe declaration {n}"
        let ax ← collectAxioms n
        for a in ax do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected dependency {a} in {n}"
        IO.println s!"{m} | {n} | {ax}"
        seen := seen.push m
        count := count + 1
  for m in mods do
    unless seen.contains m do throwError "Missing module {m}"
  IO.println s!"Checked {count} declarations"
