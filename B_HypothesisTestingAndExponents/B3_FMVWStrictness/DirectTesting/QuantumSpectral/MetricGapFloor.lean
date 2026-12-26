import QuantumSpectral.Reading

/-! A shared, strictly positive Gram floor for the whole compact full-rank family. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m : ℕ} {T : Set (Space m)}

private theorem compact_floor {S : Set (Space m)} (cs : IsCompact S)
    (ps : ∀ G ∈ S, G.PosDef) :
    ∃ d : ℝ, 0 < d ∧ ∀ G ∈ S, (d • (1 : Space m)) * (d • (1 : Space m))ᴴ ≤ G := by
  let R := CFC.sqrt '' S
  have cr : IsCompact R := cs.image_of_continuousOn
    (CFC.continuousOn_sqrt.mono fun G hG => (ps G hG).posSemidef.nonneg)
  have unit (G) (hG : G ∈ S) : IsUnit (CFC.sqrt G) :=
    (CFC.isUnit_sqrt_iff _ (ps G hG).posSemidef.nonneg).mpr (ps G hG).isUnit
  have cont : ContinuousOn (fun P : Space m => P⁻¹) R := by
    rintro _ ⟨G,hG,rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (unit G hG)).ne_zero
  obtain ⟨K,hk⟩ := (cr.image_of_continuousOn cont).isBounded.exists_norm_le
  let L := max 1 K
  have pos : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L⁻¹,inv_pos.mpr pos,?_⟩
  intro G hG
  let P := CFC.sqrt G
  have he : P*Pᴴ = G := by
    have hh : Pᴴ = P := (CFC.sqrt_nonneg G).posSemidef.isHermitian
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self _ (ps G hG).posSemidef.nonneg
  have hl : ‖P⁻¹‖ ≤ L := (hk _ ⟨P,⟨G,hG,rfl⟩,rfl⟩).trans (le_max_right _ _)
  have h : ‖L⁻¹ • P⁻¹‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_le_iff₀ pos,mul_one]
    exact hl
  apply le_trans _ he.le
  apply (gram_factor _ P).mpr
  refine ⟨_,(gram_contraction _).mpr h,?_⟩
  rw [Matrix.mul_smul,Matrix.mul_nonsing_inv P ((isUnit_iff_isUnit_det _).mp (unit G hG))]

theorem compact_gram_floor (ht : StateFamily T) (ct : IsCompact T)
    (full : ∀ G ∈ T, IsUnit G) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      (∃ B ∈ flatStates m, (d • (1 : Space m)) * (d • (1 : Space m))ᴴ ≤ B) ∧
      ∀ G ∈ T, (d • (1 : Space m)) * (d • (1 : Space m))ᴴ ≤ Real.exp r • G := by
  have pd (G) (hG : G ∈ T) : G.PosDef :=
    (ht.2 G hG).1.posDef_iff_det_ne_zero.mpr
      ((isUnit_iff_isUnit_det _).mp (full G hG)).ne_zero
  have cs := ct.union (ct.image (continuous_id.const_smul (Real.exp r)))
  obtain ⟨d,hd,h⟩ := compact_floor cs (by
    rintro G (hG|⟨A,hA,rfl⟩)
    · exact pd G hG
    · exact (pd A hA).smul (Real.exp_pos _))
  obtain ⟨B,hB⟩ := ht.1
  exact ⟨d,hd,⟨B,ht.2 B hB,h _ (Or.inl hB)⟩,fun G hG => h _ (Or.inr ⟨G,hG,rfl⟩)⟩

theorem finite_gram_floor (ht : StateFamily T) (ft : T.Finite)
    (full : ∀ G ∈ T, IsUnit G) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      (∃ B ∈ flatStates m, (d • (1 : Space m)) * (d • (1 : Space m))ᴴ ≤ B) ∧
      ∀ G ∈ T, (d • (1 : Space m)) * (d • (1 : Space m))ᴴ ≤ Real.exp r • G :=
  compact_gram_floor ht ft.isCompact full r

end QuantumSpectral

#print axioms QuantumSpectral.compact_gram_floor
#print axioms QuantumSpectral.finite_gram_floor
