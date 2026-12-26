import QuantumErasure.Frames
import QuantumErasure.Rectangular
import QuantumErasure.Powers

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

private theorem invertible_sqrt {a : Matrix α α ℂ} (ha : a.PosDef) :
    IsUnit (CFC.sqrt a) := by
  have h : IsUnit (CFC.sqrt a * (CFC.sqrt a)ᴴ) := by
    rw [prep_factor ha.posSemidef]
    exact ha.isUnit
  exact (IsUnit.mul_iff.mp h).1

omit [Fintype ι] [DecidableEq ι] in
private theorem supported_prep (J : Matrix ι α ℂ) (a : Matrix α α ℂ)
    (ha : a.PosDef) : (J * CFC.sqrt a) * (J * CFC.sqrt a)ᴴ = J * a * Jᴴ := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc J _ (CFC.sqrt a)ᴴ,
    prep_factor ha.posSemidef]

omit [DecidableEq ι] in
private theorem supported_trace (J : Matrix ι α ℂ) (a : Matrix α α ℂ)
    (hj : Jᴴ * J = 1) (ha : IsFaithfulState a) :
    ((J * CFC.sqrt a) * (J * CFC.sqrt a)ᴴ).trace = 1 := by
  rw [supported_prep J a ha.1, trace_mul_cycle, hj, Matrix.one_mul, ha.2]

/-- Failure effects in support coordinates. Both ranks can be smaller than
the ambient dimension. The two weights must be faithful only on their own supports. -/
theorem supported_iff (J : Matrix ι α ℂ) (K : Matrix ι β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ) (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1)
    (ha : IsFaithfulState a) (hb : IsFaithfulState b)
    (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) :
    Converts (J * a * Jᴴ) (K * b * Kᴴ) p q ↔
    ∃ L : Matrix α α ℂ, ∃ R : Matrix β β ℂ,
      L.PosSemidef ∧ R.PosSemidef ∧
      (1 - L).PosSemidef ∧ (1 - R).PosSemidef ∧
      (fromBlocks L (Jᴴ * K) (Jᴴ * K)ᴴ R).PosSemidef ∧
      (a * L).trace.re ≤ p ∧ (b * R).trace.re ≤ q := by
  have h := (gram_iff _ _ p q (supported_trace J a hj ha) (supported_trace K b hk hb) hp hq).trans
    (frame_failure_gram_iff J K _ _ (invertible_sqrt ha.1) (invertible_sqrt hb.1) p q)
  rw [supported_prep J a ha.1, supported_prep K b hb.1, hj, hk,
    prep_factor ha.1.posSemidef, prep_factor hb.1.posSemidef] at h
  rw [h]
  constructor
  · rintro ⟨L, R, hl, hr, hg, h0, h1⟩
    exact ⟨L, R, hg.submatrix Sum.inl, hg.submatrix Sum.inr, hl, hr, hg, h0, h1⟩
  · rintro ⟨L, R, _, _, hi, hj', h'⟩
    exact ⟨L, R, hi, hj', h'⟩

/-- Q21, control note 8, equation (3), with both tensor powers genuine.
All n,m including zero. The target probabilities may lie on the boundary. -/
theorem formula_three (J : Matrix ι α ℂ) (K : Matrix ι β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ) (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1)
    (ha : IsFaithfulState a) (hb : IsFaithfulState b)
    (p q : ℝ) (n m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies (tensorPowerMat (J * a * Jᴴ) n) (tensorPowerMat (K * b * Kᴴ) n) p q m ↔
    ∃ L : Matrix (Fin n → α) (Fin n → α) ℂ, ∃ R : Matrix (Fin n → β) (Fin n → β) ℂ,
      L.PosSemidef ∧ R.PosSemidef ∧
      (1 - L).PosSemidef ∧ (1 - R).PosSemidef ∧
      (fromBlocks L (rectPower (Jᴴ * K) n) (rectPower (Jᴴ * K) n)ᴴ R).PosSemidef ∧
      (tensorPowerMat a n * L).trace.re ≤ p^m ∧
      (tensorPowerMat b n * R).trace.re ≤ q^m := by
  rw [copies_iff _ _ _ _ _ hp hp' hq hq']
  have h := supported_iff _ _ _ _ (rectPower_iso J hj n) (rectPower_iso K hk n)
    (tensorPowerMat_isFaithfulState ha n) (tensorPowerMat_isFaithfulState hb n)
    (p^m) (q^m) (pow_le_one₀ hp hp') (pow_le_one₀ hq hq')
  rw [rectPower_state, rectPower_state, rectPower_star, rectPower_mul] at h
  exact h

end QuantumErasure
