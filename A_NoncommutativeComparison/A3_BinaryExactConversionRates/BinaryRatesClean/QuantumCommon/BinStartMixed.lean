import QuantumCommon.BinStartAuto

/-! A mixed second target prevents the reduction to a single unambiguous flag. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

theorem binStart_mixed_failure :
    ∃ X Z : Sq (Fin 2), IsQuantumState X ∧ IsQuantumState Z ∧ Z.PosDef ∧
      (∃ w : Fin 2 → Fin 2 → ℂ,
        Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) 1) (fun i => diagonal (w i)) ∧
        Exact (fun i => diagonal (w i)) ![X,Z]) ∧
      ¬ (X - ((binMiss X Z ^ 1 : ℝ):ℂ) • Z).PosSemidef := by
  let X := letterState (0 : Fin 2)
  let Z := realDiag (binAux 1)
  have hx : IsQuantumState X := letter_state _
  have hp : Z.PosDef := (binAux_state 1).1
  have hz : IsQuantumState Z := ⟨hp.posSemidef,(binAux_state 1).2⟩
  have he : binFlagProj Z = 1 := by
    have h := congrArg (fun M => M * Z⁻¹) (binFlagProj_fix Z)
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Z.isUnit_iff_isUnit_det.mp hp.isUnit),
      Matrix.mul_one] at h
    exact h
  have hm : binMiss X Z = 1 := by rw [binMiss,he,Matrix.one_mul,hx.2,Complex.one_re]
  refine ⟨X,Z,hx,hz,hp,?_,?_⟩
  · let w : Fin 2 → Fin 2 → ℂ :=
      ![fun i => if 0 = i then 1 else 0, fun i => (binAux 1 i : ℂ)]
    have hw : (fun i => diagonal (w i)) = ![X,Z] := by
      funext i
      fin_cases i <;> rfl
    refine ⟨w,?_⟩
    rw [hw]
    exact ⟨single_copy_out _,exact_id _⟩
  · rw [hm,one_pow,Complex.ofReal_one,one_smul]
    intro h
    have hxz := short_eq_of_order h (by rw [hx.2,hz.2])
    have h₁ : X 1 1 = 0 := by simp [X,letterState]
    rw [hxz] at h₁
    have hn : (0:ℂ) < Z 1 1 := by
      rw [show Z = realDiag (binAux 1) from rfl,realDiag,diagonal_apply_eq]
      exact_mod_cast binAux_pos 1 1
    exact hn.ne h₁.symm

end QuantumCommon
