import QuantumCommon.PrefixProject

/-! Approximation by a vector perpendicular to both ranges. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

private theorem approx_scalar {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ≤ 1/4) (he : a + b = c) (h : b + a ^ 2 ≤ c * t) : a ≤ 4 * t ∨ a = 0 := by
  rcases ha.eq_or_lt with h' | h'
  · exact Or.inr h'.symm
  left
  apply le_of_mul_le_mul_left _ h'
  rw [← he, add_mul] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left ht hb, hb, sq_nonneg a]

theorem prefix_approx (hp : P.PosSemidef) (hi : P * P = P)
    (hq : Q.IsHermitian) (hj : Q * Q = Q) (x : F → ℂ)
    (hx : ∑ t, ‖x t‖ ^ 2 = 1) (hz : P *ᵥ x = 0) {τ : ℝ} (ht : τ^2 ≤ 1/4)
    (hl : ((P + vecProj x) * Q).trace.re ≤ τ^2) :
    ∃ a : F → ℂ, (∀ u, P *ᵥ u = u → star u ⬝ᵥ a = 0) ∧
      (∀ v, Q *ᵥ v = v → star a ⬝ᵥ v = 0) ∧
      (∑ t, ‖a t‖ ^ 2) ≤ 1 ∧ (∑ t, ‖a t - x t‖ ^ 2) ≤ 4 * τ^2 := by
  let W := LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin
  obtain ⟨c,hc,h⟩ := prefix_project W x
  have hpx (u : F → ℂ) : P *ᵥ u ∈ W := Submodule.mem_sup_left ⟨u,rfl⟩
  have hqy (v : F → ℂ) : Q *ᵥ v ∈ W := Submodule.mem_sup_right ⟨v,rfl⟩
  have ho := h c hc
  have he := prefix_pyth c (x - c) ho
  rw [add_sub_cancel, hx] at he
  refine ⟨x - c, fun u hu => h _ (hu ▸ hpx u), fun v hv => ?_, ?_, ?_⟩
  · have hm := h v (by rw [← hv]; exact hqy v)
    rw [Matrix.star_dotProduct, hm, star_zero]
  · rw [he]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpc : P *ᵥ c = 0 := by
    have hu := h _ (hpx c)
    rw [← prefix_move hp.isHermitian, Matrix.mulVec_sub, hz, zero_sub, dotProduct_neg,
      neg_eq_zero] at hu
    apply (star_dotProduct_self_eq_zero_iff _).mp
    rw [← prefix_move hp.isHermitian, Matrix.mulVec_mulVec, hi, hu]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨z, rfl⟩, hv⟩ := Submodule.mem_sup.mp hc
  let v := Q *ᵥ z
  change P *ᵥ u + v = c at hv
  have hqv : Q *ᵥ v = v := by unfold v; rw [Matrix.mulVec_mulVec, hj]
  have hvc : c + P *ᵥ v = v := by
    rw [← hv, Matrix.mulVec_add, Matrix.mulVec_mulVec, hi] at hpc
    rw [← hv, add_right_comm, hpc, zero_add]
  have hu : star c ⬝ᵥ (P *ᵥ v) = 0 := by
    rw [prefix_move hp.isHermitian, hpc, star_zero, zero_dotProduct]
  have he' := prefix_pyth _ _ hu
  rw [hvc] at he'
  have hvx : star v ⬝ᵥ x = star c ⬝ᵥ c := by
    rw [dotProduct_sub, sub_eq_zero] at ho
    rw [← hvc, star_add, add_dotProduct, ← prefix_move hp.isHermitian, hz, dotProduct_zero,
      add_zero, ho]
  have hb := (prefix_cap hq hj (hp.add (vecProj_posSemidef x)) v hqv).trans
    (mul_le_mul_of_nonneg_left hl (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hvp : star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← prefix_move hp.isHermitian, Matrix.mulVec_mulVec v P P, hi]
  rw [Matrix.add_mulVec, dotProduct_add, hvp, dotProduct_vecProj_mulVec, hvx,
    star_dotProduct_self_eq_sum_norm_sq, star_dotProduct_self_eq_sum_norm_sq,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_re] at hb
  have hs := approx_scalar (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht he'.symm hb
  simp only [Pi.sub_apply, sub_sub_cancel_left, norm_neg]
  exact hs.elim id fun e => e.trans_le (by positivity)

end QuantumCommon
