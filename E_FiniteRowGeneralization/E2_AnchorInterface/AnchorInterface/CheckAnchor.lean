import AnchorInterface
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (["RowSupport.AnchorComparison","AnchorInterface.Results","AnchorComparison","FreeComparison","ReturnRates","OuterComparison.OuterBinary","OuterComparison.OuterEquivalence","OuterComparison.OuterLimit"] : List String).contains mod.toString then
        if ci.isAxiom then throwError "Unexpected primitive {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {name}"
        IO.println s!"{mod} | {name} | {axs}"
        total := total + 1
  if total == 0 then throwError "No declarations found"
  IO.println s!"Checked {total} declarations"
