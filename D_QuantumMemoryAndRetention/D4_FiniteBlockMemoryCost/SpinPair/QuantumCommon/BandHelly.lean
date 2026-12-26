import QuantumCommon.BandCap

noncomputable section
namespace QuantumCommon
open Real

/-- The maximin of any pair-witness table is a single simultaneous witness
    for a finite, nonempty family of order-convex constraints. -/
theorem band_pair_center {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → ℝ → Prop)
    (hconv : ∀ i, ∀ x y z, x ≤ y → y ≤ z → P i x → P i z → P i y)
    (hpair : ∀ i j, ∃ r, P i r ∧ P j r) : ∃ r, ∀ i, P i r := by
  classical
  choose f hf using hpair
  have hrow : ∀ i, ∃ j, ∀ k, f i j ≤ f i k := by
    intro i
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (f i) Finset.univ_nonempty
    exact ⟨j,fun k => hj k (Finset.mem_univ _)⟩
  choose u hu using hrow
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ (fun i => f i (u i))
    Finset.univ_nonempty
  exact ⟨f v (u v),fun i => hconv i _ _ _ (hv i (Finset.mem_univ _))
    (hu v i) (hf i (u i)).1 (hf v i).2⟩

theorem band_gaussian_between {N : ℕ} {γ W x y z : ℝ} (b : Fin N)
    (hγ : 0 ≤ γ) (hxy : x ≤ y) (hyz : y ≤ z) :
    sourceGaussian γ W x b ≤ sourceGaussian γ W y b ∨
    sourceGaussian γ W z b ≤ sourceGaussian γ W y b := by
  unfold sourceGaussian
  rw [Real.exp_le_exp, Real.exp_le_exp, div_pow, div_pow, div_pow]
  rcases le_total y (b.val:ℝ) with h|h
  · left
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hγ)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left hxy _) 2
  · right
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hγ)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [← neg_sq, neg_sub, ← neg_sq ((b.val:ℝ)-z), neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right hyz _) 2

end QuantumCommon
