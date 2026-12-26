import QuantumCommon.DriftAnchor

noncomputable section
namespace QuantumCommon
open Real

theorem drift_window {n : ℕ} {V r ρ L w : ℝ} {z : ℝ → ℝ → ℝ}
    (hn : 0 < n) (hw : 1 ≤ w) (hs : w^3 ≤ (n:ℝ)) (hρ : 2/w^2 ≤ ρ)
    (hL : 0 ≤ L) (hr : z V V = r) (hz : driftLipschitz V ρ L z) :
    let f := n*V-(n:ℝ)/w^2
    let B := 1+L/4
    ∃ Z : ℝ, |Z-n*r| ≤ 2*L*n/w ∧
      ∀ t : ℝ, f-1/4*min ((n:ℝ)/w^2) (√(n*w)) ≤ t → t ≤ f →
      ∀ k : Fin (n/2+1), |(k.val:ℝ)-Z| ≤ √(n*w) →
        |(k.val:ℝ)-n*z (t/n) (f/n)| ≤ B*√(n*w) ∧
        driftCost n w k (z (t/n) (f/n)) ≤ B^2+B^3 := by
  intro f B
  have hn' : 0 < (n:ℝ) := by positivity
  have hw' := zero_lt_one.trans_le hw
  refine ⟨n*z (f/n) (f/n),(drift_anchor hn' hw' hρ hr hz).trans
    (div_le_div_of_nonneg_left (by positivity) hw' (by nlinarith)),?_⟩
  intro t ht ht' k hk
  have h : |(k.val:ℝ)-n*z (t/n) (f/n)| ≤ B*√(n*w) := by
    refine (abs_sub_le _ ((n:ℝ)*z (f/n) (f/n)) _).trans ?_
    exact (add_le_add hk (drift_motion hn' hw' hρ hL hz ht ht')).trans_eq
      (by unfold B; ring)
  exact ⟨h,drift_cost_bound hn' hw' hs (by unfold B; positivity) h⟩

end QuantumCommon
