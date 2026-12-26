import QuantumCommon.TargetSums

/-! Squared geometric weights below energy cutoffs. -/
namespace QuantumCommon
open Real

variable {S T : Finset ℕ} {a d w σ τ E F t u : ℝ}

private theorem geometric_bound {x : ℝ} (hx : 0 < x) :
    1 / (1 - exp (-x)) ≤ 1 + 1 / x := by
  have he : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht : exp (-x) * (x+1) ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact add_one_le_exp x
  rw [div_le_iff₀ (sub_pos.mpr he)]
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [mul_right_comm _ _ x, add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
  linarith

private theorem reverse_sum (r : ℝ) (hr : 0 < r) (hlt : r < 1)
    (R : ℕ) (hR : ∀ i ∈ S, i ≤ R) :
    ∑ i ∈ S, r^(R-i) ≤ 1 / (1-r) := by
  have hinj : Set.InjOn (fun i => R-i) ↑S := by
    intro i hi j hj h
    have := hR i hi
    have := hR j hj
    change R-i = R-j at h
    omega
  have hs : S.image (fun i => R-i) ⊆ Finset.range (R+1) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_image (f := fun i => r^i) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pow_nonneg hr.le i)).trans ?_
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  linarith only [geom_sum_mul r (R+1), pow_nonneg hr.le (R+1)]

theorem target_geometric_sum (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (hσ : d ≤ σ) (hS : ∀ i ∈ S, E + σ*i ≤ t) :
    ∑ i ∈ S, exp (-a * (t-(E+σ*i)) / w)^2 ≤ 1 + w / (2*a*d) := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs, Finset.sum_empty]
    positivity
  let R := S.max' hs
  have hR : ∀ i ∈ S, i ≤ R := fun i hi => S.le_max' i hi
  have htop := hS R (S.max'_mem hs)
  let x := 2*a*d/w
  have hx : 0 < x := by unfold x; positivity
  have he : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hg := geometric_bound hx
  rw [show 1/x = w/(2*a*d) by unfold x; rw [one_div, inv_div]] at hg
  refine le_trans ?_ ((reverse_sum _ (exp_pos _) he R hR).trans hg)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i : ℝ) ≤ R := by exact_mod_cast hR i hi
  have ht : d * ((R:ℝ)-i) ≤ t-(E+σ*i) := by
    have hm := mul_le_mul_of_nonneg_right hσ (sub_nonneg.mpr hi')
    linarith
  rw [sq, ← exp_add, ← exp_nat_mul, Nat.cast_sub (hR i hi), exp_le_exp]
  unfold x
  rw [← add_div, ← neg_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  linarith only [mul_le_mul_of_nonneg_left ht ha.le]

theorem target_mass_geometric {c s C : ℝ} {h : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hw : 0 < w) (hσ : d ≤ σ) (hτ : d ≤ τ)
    (hS : ∀ i ∈ S, E + σ*i ≤ t) (hT : ∀ j ∈ T, F + τ*j ≤ u)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |spinEntry c s h i j| ≤
      C * exp (-a * (t-(E+σ*i)) / w) * exp (-a * (u-(F+τ*j)) / w)) :
    targetMass c s h S T ≤ (C * (1 + w / (2*a*d)))^2 :=
  target_mass_separable _ _ (target_geometric_sum ha hd hw hσ hS)
    (target_geometric_sum ha hd hw hτ hT) hM

theorem target_mass_linear {c s C : ℝ} {h : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hw : 1 ≤ w) (hσ : d ≤ σ) (hτ : d ≤ τ)
    (hS : ∀ i ∈ S, E + σ*i ≤ t) (hT : ∀ j ∈ T, F + τ*j ≤ u)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |spinEntry c s h i j| ≤
      C * exp (-a * (t-(E+σ*i)) / w) * exp (-a * (u-(F+τ*j)) / w)) :
    targetMass c s h S T ≤ (C * (w * (1 + 1 / (2*a*d))))^2 := by
  have hw' := zero_lt_one.trans_le hw
  refine (target_mass_geometric ha hd hw' hσ hτ hS hT hM).trans ?_
  rw [mul_pow C, mul_pow C]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add hw le_rfl

end QuantumCommon
