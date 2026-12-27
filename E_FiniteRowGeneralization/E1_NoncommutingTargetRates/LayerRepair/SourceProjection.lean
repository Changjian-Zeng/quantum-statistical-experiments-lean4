import LayerPreparation

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι I : Type} [Fintype I] [DecidableEq I] {X : ι → Sq I} {σ τ : Sq I}

/-- Test the complement of the anchor support and prepare one of two states. -/
theorem source_projection_formula (hσ : IsQuantumState σ) (hτ : IsQuantumState τ) :
    ∃ (E : Sq I) (G : CPTPMap I I), BinaryEffect E ∧ E * E = E ∧
      LinearMap.range (1-E).mulVecLin = LinearMap.range σ.mulVecLin ∧
      ∀ A : Sq I, IsQuantumState A →
        ((E*A).trace.re = 0 ↔ LinearMap.range A.mulVecLin ≤ LinearMap.range σ.mulVecLin) ∧
        G.apply A = (E*A).trace.re • τ + (1-(E*A).trace.re) • σ := by
  obtain ⟨P,hp,pp,hr⟩ := exists_return_projection (LinearMap.range σ.mulVecLin)
  let E := 1-P
  have ee : E * E = E := by
    unfold E
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, pp, sub_self, sub_zero]
  have ec : 1-E = P := sub_sub_cancel _ _
  have he : BinaryEffect E := by
    have hh : Eᴴ = E := by rw [show E = 1-P from rfl, conjTranspose_sub, conjTranspose_one, hp.eq]
    constructor
    · simpa only [hh,ee] using Matrix.posSemidef_conjTranspose_mul_self E
    · rw [ec]
      simpa only [hp.eq,pp] using Matrix.posSemidef_conjTranspose_mul_self P
  obtain ⟨Φ,hΦ⟩ := constant_state_channel Unit τ hτ
  obtain ⟨Ψ,hΨ⟩ := constant_state_channel Unit σ hσ
  obtain ⟨Λ,hΛ⟩ := physical_switch Φ Ψ he.1 he.2
  let e := (Equiv.uniqueProd I Unit).symm
  refine ⟨E,relabel e (Equiv.refl _) Λ,he,ee,by rw [ec,hr],?_⟩
  intro A ha
  constructor
  · have hz : (E*A).trace.re = 0 ↔ E*A = 0 := by
      rw [← (positive_trace_product he.1 ha.1).2, he.trace_real ha]
      simp
    rw [hz]
    unfold E
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero]
    refine ⟨fun h => ?_, fun h => (return_projection_mul pp hr h).symm⟩
    rw [← hr]
    rintro _ ⟨v,rfl⟩
    refine ⟨A *ᵥ v,?_⟩
    change P *ᵥ (A *ᵥ v) = A *ᵥ v
    rw [mulVec_mulVec,← h]
  · have hu : ((1 : Sq Unit) ⊗ₖ A).submatrix e e = A := by
      ext i j
      simp [e,Equiv.uniqueProd]
    have hc : ((1-E)*A).trace = 1-(E*A).trace := by
      rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,ha.2]
    rw [← hu, relabel_apply, hΛ, hΦ, hΨ, hc, he.trace_real ha, hu]
    have ht : (1 : Sq Unit).trace = 1 := by simp
    rw [ht, one_smul, one_smul]
    change ((E*A).trace.re : ℂ) • τ +
      (1 - ((E*A).trace.re : ℂ)) • σ = _
    rw [Complex.coe_smul]
    have hq : (1 - (E*A).trace.re : ℂ) =
        ((1-(E*A).trace.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hq, Complex.coe_smul]

/-- The second pass retains exactly the outer probability of the chosen reset state. -/
theorem source_projection_with (hx : ∀ i, IsQuantumState (X i)) (j : ι)
    (hτ : IsFaithfulState τ) :
    ∃ (G : CPTPMap I I) (α : ℝ), α ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i, InsideRow X j i → G.apply (X i) = X j) ∧
      (∀ i, ¬ InsideRow X j i → IsFaithfulState (G.apply (X i))) ∧
      ∀ i, G.apply (G.apply (X i)) = α • G.apply (X i) + (1-α) • X j := by
  obtain ⟨E,G,he,_,_,hG⟩ := source_projection_formula (hx j) hτ.isQuantumState
  have inner (i : ι) (hi : InsideRow X j i) : G.apply (X i) = X j := by
    rw [(hG _ (hx i)).2,(hG _ (hx i)).1.mpr hi,zero_smul,sub_zero,one_smul,zero_add]
  refine ⟨G,(E*τ).trace.re,he.prob hτ.isQuantumState,inner,?_,?_⟩
  · intro i hi
    have hq := he.prob (hx i)
    have hp := lt_of_le_of_ne hq.1 (Ne.symm (mt (hG _ (hx i)).1.mp hi))
    refine ⟨?_,(G.apply_trace _).trans (hx i).2⟩
    rw [(hG _ (hx i)).2]
    exact (hτ.1.smul hp).add_posSemidef ((hx j).1.smul (sub_nonneg.mpr hq.2))
  · intro i
    have lin (a b : ℝ) (A B : Sq I) :
        G.apply (a • A + b • B) = a • G.apply A + b • G.apply B := by
      let L := G.toLinearMap.restrictScalars ℝ
      change L (a • A + b • B) = a • L A + b • L B
      rw [map_add,map_smul,map_smul]
    rw [(hG _ (hx i)).2,lin,(hG _ hτ.isQuantumState).2,inner j le_rfl]
    module

theorem source_projection [Nonempty I] (hx : ∀ i, IsQuantumState (X i)) (j : ι) :
    ∃ (G : CPTPMap I I) (α : ℝ), α ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i, InsideRow X j i → G.apply (X i) = X j) ∧
      (∀ i, ¬ InsideRow X j i → IsFaithfulState (G.apply (X i))) ∧
      ∀ i, G.apply (G.apply (X i)) = α • G.apply (X i) + (1-α) • X j := by
  have ne : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : IsFaithfulState ((Fintype.card I : ℝ)⁻¹ • (1 : Sq I)) := by
    refine ⟨PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)),?_⟩
    rw [trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,inv_mul_cancel₀ ne]
  exact source_projection_with hx j ht

end QuantumCommon
