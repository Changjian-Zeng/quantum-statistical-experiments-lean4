import QuantumCommon.CalibCompact

/-! The four-dimensional construction has exactly two-dimensional row supports. -/
namespace QuantumCommon
open Module
variable {n : ℕ}

theorem compactSource_finrank (i : SharpLabels n) :
    finrank ℂ (compactSource n i) = 2 := by
  let f : compactSource n i →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v.val 0,v.val 2]
      map_add' := by intro v w; ext k; fin_cases k <;> rfl
      map_smul' := by intro c v; ext k; fin_cases k <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      have h0 : v.val 0 = w.val 0 := congrFun he 0
      have h2 : v.val 2 = w.val 2 := congrFun he 1
      apply Subtype.ext
      funext k
      fin_cases k
      · exact h0
      · exact v.property.1.trans ((congrArg (fun z => _ * z) h0).trans w.property.1.symm)
      · exact h2
      · exact v.property.2.trans ((congrArg (fun z => _ * z) h2).trans w.property.2.symm)
    · intro x
      let v : Fin 4 → ℂ := ![x 0,(if i.1 then 1 else 0 : ℂ) * x 0,x 1,compactCode i * x 1]
      refine ⟨⟨v,⟨rfl,rfl⟩⟩,?_⟩
      funext k
      fin_cases k <;> rfl
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

theorem compactSource_finrank_le_two (i : SharpLabels n) :
    finrank ℂ (compactSource n i) ≤ 2 := (compactSource_finrank i).le

end QuantumCommon
