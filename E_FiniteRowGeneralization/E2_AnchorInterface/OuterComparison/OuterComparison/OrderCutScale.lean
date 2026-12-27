import QuantumCommon.OrderDomain

/-! A family proportional on the input remains proportional after
all directed order comparisons, including rows of zero mass. -/
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder

theorem outer_shared_shape {τ I J : Type} [Fintype J]
    {Q : Sq J} {C : τ → Sq I} {B : τ → Sq J} {A : Sq I} {p : τ → ℝ}
    (hb : ∀ i, (B i).PosSemidef) (hs : ∀ i, Q * B i * Q = B i)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, C i = p i • A)
    (ht : ∀ i, (B i).trace.re ≤ p i)
    (ho : ∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef →
      (c • B j - B i).PosSemidef) :
    ∃ D : Sq J, D.PosSemidef ∧ Q * D * Q = D ∧ D.trace.re ≤ 1 ∧ ∀ i, B i = p i • D := by
  have zero {i : τ} (hi : p i = 0) : B i = 0 := by
    have h := ho i i 0 le_rfl (by
      rw [hc,hi,zero_smul,zero_smul,sub_self]
      exact PosSemidef.zero)
    rw [zero_smul] at h
    exact le_antisymm (sub_nonneg.mp h.nonneg) (hb i).nonneg
  by_cases h : ∃ j, 0 < p j
  · obtain ⟨j,hj⟩ := h
    refine ⟨(p j)⁻¹ • B j,(hb j).smul (inv_pos.mpr hj).le,?_,?_,?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hs]
    · rw [trace_smul,Complex.smul_re,smul_eq_mul,inv_mul_le_iff₀ hj,mul_one]
      exact ht j
    · have cmp (k l : τ) (hl : 0 < p l) : ((p k / p l) • B l - B k).PosSemidef := by
        apply ho k l _ (div_nonneg (hp _) hl.le)
        rw [hc,hc,smul_smul,div_mul_cancel₀ _ hl.ne',sub_self]
        exact PosSemidef.zero
      intro i
      rcases (hp i).eq_or_lt with hi|hi
      · rw [zero hi.symm, ← hi, zero_smul]
      rw [smul_smul, ← div_eq_mul_inv]
      have e : p i / p j * (p j / p i) = 1 := by field_simp
      have lower := (cmp j i hi).smul (div_nonneg hi.le hj.le)
      rw [smul_sub, smul_smul, e, one_smul] at lower
      exact le_antisymm (sub_nonneg.mp (cmp i j hj).nonneg) (sub_nonneg.mp lower.nonneg)
  · push Not at h
    refine ⟨0, PosSemidef.zero, by simp, by simp,fun i => ?_⟩
    rw [zero (le_antisymm (h i) (hp i)), smul_zero]

end QuantumCommon
