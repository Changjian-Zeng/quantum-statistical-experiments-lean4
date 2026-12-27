import CtMartError

namespace CentralTargetRates
open Finset QuantumCommon

theorem scale_div_bound {x μ B : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (h : |x| ≤ B * μ) :
    |x / μ| ≤ B := by
  rcases hμ.eq_or_lt with h0|h0
  · rw [← h0,div_zero,abs_zero]
    exact hB
  rw [abs_div,abs_of_pos h0]
  exact (div_le_iff₀ h0).mpr h

theorem scale_div_restore {x μ B : ℝ} (h : |x| ≤ B * μ) : μ * (x / μ) = x := by
  by_cases h0 : μ = 0
  · rw [h0,mul_zero] at h
    rw [abs_nonpos_iff.mp h,zero_div,mul_zero]
  exact mul_div_cancel₀ _ h0

variable {T W : Type} [Fintype T] [Fintype W]
local notation "Rows" => T → W → ℝ

theorem solve_estimate (d : T → ℝ) (hd : ∀ i, 1/2 ≤ d i)
    (g y : Rows) (h : ∀ i u, |y i u - d i * g i u| ≤ 1/4 * ‖g‖) :
    ‖g‖ ≤ 4 * ‖y‖ := by
  have hu : ‖g‖ ≤ 2 * (‖y‖ + 1/4 * ‖g‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u => ?_
    rw [Real.norm_eq_abs]
    have hb : |y i u| ≤ ‖y‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm y i))
    have he := (abs_sub (y i u) (y i u - d i * g i u)).trans (add_le_add hb (h i u))
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (show 0 ≤ d i by linarith [hd i])] at he
    linarith only [he,mul_le_mul_of_nonneg_right (hd i) (abs_nonneg (g i u))]
  linarith

theorem solve_centered (μ : Rows) (hμ : ∀ i u, 0 ≤ μ i u)
    (d : T → ℝ) (hd : ∀ i, 1/2 ≤ d i)
    (E : (Rows) →ₗ[ℝ] (Rows))
    (hE : ∀ g i u, |E g i u| ≤ 1/4 * ‖g‖ * μ i u)
    (hz : ∀ g i, ∑ u, E g i u = 0)
    (b : Rows) {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ i u, |b i u| ≤ η * μ i u)
    (hs : ∀ i, ∑ u, b i u = 0) :
    ∃ g : Rows, ‖g‖ ≤ 4 * η ∧
      (∀ i, ∑ u, μ i u * g i u = 0) ∧
      ∀ i u, d i * μ i u * g i u + E g i u = b i u := by
  let A : (Rows) →ₗ[ℝ] (Rows) :=
    { toFun := fun g i u => d i * g i u + E g i u / μ i u
      map_add' := by
        intro x y
        funext i u
        simp only [map_add,Pi.add_apply]
        ring
      map_smul' := by
        intro r x
        funext i u
        simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
  have he (g : Rows) : ‖g‖ ≤ 4 * ‖A g‖ := by
    refine solve_estimate d hd _ _ fun i u => ?_
    change |d i * g i u + E g i u / μ i u - _| ≤ _
    rw [add_sub_cancel_left]
    exact scale_div_bound (hμ _ _) (by positivity) (hE g i u)
  have hin : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro g hg
    have h := he g
    rw [hg,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  let r : Rows := fun i u => b i u / μ i u
  have hr : ‖r‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hη).mpr fun u => ?_
    rw [Real.norm_eq_abs]
    exact scale_div_bound (hμ _ _) hη (hb i u)
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective hin r
  have heq (i : T) (u : W) : d i * μ i u * g i u + E g i u = b i u := by
    have h := congrFun (congrFun hg i) u
    change d i * g i u + E g i u / μ i u = b i u / μ i u at h
    have h' := congrArg (μ i u * ·) h
    rw [mul_add,scale_div_restore (hE g i u),scale_div_restore (hb i u)] at h'
    rw [mul_right_comm,mul_comm _ (μ i u)]
    exact h'
  refine ⟨g,(he g).trans (by rw [hg]; gcongr),?_,heq⟩
  intro i
  have h := sum_congr (s₁ := univ) rfl (fun u _ => heq i u)
  rw [sum_add_distrib,hz,add_zero,hs] at h
  apply (mul_eq_zero.mp (show d i * (∑ u, μ i u * g i u) = 0 from ?_)).resolve_left
    (by linarith [hd i])
  simpa only [mul_sum,← mul_assoc] using h

end CentralTargetRates
