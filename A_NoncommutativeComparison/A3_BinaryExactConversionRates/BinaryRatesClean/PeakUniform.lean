import PeakRatio

noncomputable section
namespace RayForms
open Real Filter Topology

set_option maxHeartbeats 500000

theorem peak_small {b : ℝ} {N s : ℕ → ℝ} (hb : 0 < b)
    (hn : Tendsto N atTop atTop) (hs : ∀ n, s n < b / 4) :
    ∀ᶠ n in atTop, exp 1 * exp (N n * (s n - b)) < 1 := by
  filter_upwards [hn.eventually (eventually_gt_atTop (2 / b))] with n h
  rw [← exp_add, exp_lt_one_iff]
  have hp := (show 0 < 2 / b by positivity).trans h
  have hm := (div_lt_iff₀ hb).mp h
  linarith only [hm, mul_lt_mul_of_pos_left (hs n) hp]

theorem peak_uniform {ψ : ℕ → ℝ → ℝ} {N s : ℕ → ℝ} {b D η C d : ℝ}
    (p : ∀ n, PeakData (ψ n) (N n) b D η C) (hn : Tendsto N atTop atTop)
    (pk : ∀ n, PeakAt (ψ n) (N n) b D (s n)) (hs : ∀ n, s n < b / 4)
    (lim : Tendsto (fun n => 2 * D * s n) atTop (𝓝 d)) (hd : 1 ≤ d)
    (base : ∀ n, exp (η * N n) ≤ ψ n (exp (N n * (s n - b))))
    {J : Type} [Fintype J] (u : J → ℝ) (hu : ∀ i, 0 < u i) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, let x := exp (N n * (s n - b))
             x < 1 ∧ 1 ≤ ε * ψ n x ∧ ∀ i, x / u i < 1 ∧
               ψ n (x / u i) ≤ (u i ^ (-d) + ε) * ψ n x := by
  have tv : Tendsto (fun n => ψ n (exp (N n * (s n - b)))) atTop atTop :=
    tendsto_atTop_mono base (tendsto_exp_atTop.comp (hn.const_mul_atTop (p 0).he))
  have all : ∀ᶠ n in atTop, ∀ i, exp (N n * (s n - b)) / u i < 1 ∧
      ψ n (exp (N n * (s n - b)) / u i) ≤
        (u i ^ (-d) + ε) * ψ n (exp (N n * (s n - b))) :=
    eventually_all.mpr (fun i => peak_ratio p hn pk hs lim hd (hu i) he)
  obtain ⟨n, big, rest⟩ :=
    ((tv.const_mul_atTop he).eventually (eventually_ge_atTop 1) |>.and all).exists
  exact ⟨n, exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (p n).hn
    (by linarith [(p n).hb, hs n])), big, rest⟩

end RayForms

#print axioms RayForms.peak_small
#print axioms RayForms.peak_uniform
