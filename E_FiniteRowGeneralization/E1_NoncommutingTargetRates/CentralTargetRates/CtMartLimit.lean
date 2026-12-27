import CtMartLimitCost

namespace CentralTargetRates
open Real Filter Topology

theorem stage_decay {c : ℝ} (hc : 0 < c) (w : ℝ) :
    ∀ᶠ n : ℕ in atTop, w*n ≤ exp (c*n/2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16*w/c^2))]
    with n hn
  calc
    _ ≤ (c*n/4)^2 := by
      have h := (div_le_iff₀ (by positivity)).mp hn
      linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]
    _ ≤ exp (c*n/4)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (c*n/4)]) _
    _ = exp (c*n/2) := by rw [sq,← exp_add]; congr 1; ring

theorem stage_room {c p g H ξ : ℝ} {n m k : ℕ} (hc : 0 < c)
    (hp : 0 < p) (hg : 0 < g) (hg' : g ≤ 1) (hH : 1 ≤ H) (hξ : 0 < ξ)
    (hu : ξ / (p^k*g^k) ≤ exp (-(c*n/2)))
    (hw : 352*((k:ℝ)+1) + 32*H ≤ exp (c*n/2))
    (ha : (m.choose k : ℝ) ≤ exp (c*n/2)) (hb : (m.choose (k+1) : ℝ) ≤ exp (c*n/2)) :
    32*ξ ≤ p^k*g^k/H ∧
      8*(4*(1 + (m.choose k : ℝ) + m.choose (k+1))*exp (-c*n) + 32*ξ / p^k) ≤
        1/((k:ℝ)+1) := by
  have hH' : 0 < H := by linarith
  have hp' : 0 < p^k := by positivity
  have hv : ξ / p^k ≤ exp (-(c*n/2)) :=
    (div_le_div_of_nonneg_left hξ.le (by positivity)
      (mul_le_of_le_one_right hp'.le (pow_le_one₀ hg.le hg'))).trans hu
  constructor
  · rw [exp_neg,← one_div] at hu
    have h := (div_le_div_iff₀ (by positivity) (exp_pos _)).mp hu
    rw [le_div_iff₀ hH']
    linarith only [h,mul_le_mul_of_nonneg_left
      (show 32*H ≤ exp (c*n/2) by linarith [Nat.cast_nonneg (α := ℝ) k]) hξ.le]
  · have h₁ : 1 ≤ exp (c*n/2) := one_le_exp (by positivity)
    have h₂ : 4 * (1 + (m.choose k:ℝ) + m.choose (k+1)) * exp (-c*n) ≤
        12 * exp (-(c*n/2)) := by
      calc
        _ ≤ (12 * exp (c*n/2)) * exp (-c*n) := by
          exact mul_le_mul_of_nonneg_right (by linarith only [h₁,ha,hb]) (exp_pos _).le
        _ = _ := by rw [mul_assoc,← exp_add]; congr 2; ring
    have h₃ : 352 * exp (-(c*n/2)) ≤ 1/((k:ℝ)+1) := by
      rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
      linarith only [hw,hH]
    rw [mul_div_assoc]
    linarith only [h₂,h₃,hv]

theorem martingale_parameters {r₀ r c : ℝ} {d : ℕ}
    (hr₀ : 0 < r₀) (hr : r₀ < r) (hc : 0 < c) (hd : 0 < d) :
    ∃ s t : ℝ, r₀ < s ∧ s < r ∧ 0 < t ∧
    ∀ C p g H : ℝ, 1 ≤ C → 0 < p → p ≤ 1 → 0 < g → g ≤ 1 → 1 ≤ H →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let m := ⌊r*n⌋₊
      let k := ⌊s*n⌋₊
      let l := ⌊t*n⌋₊
      k+1 ≤ m ∧ k + d*l ≤ m ∧
      ∃ δ ξ : ℝ, 0 < δ ∧ 0 < ξ ∧ C^n * √(2^m * ε^l) ≤ δ ∧
        (d:ℝ)^m * (2*δ) ≤ ξ ∧ 2^m * ε^l ≤ ξ ∧ ξ ≤ 1 ∧
        32*ξ ≤ p^k*g^k/H ∧
        8*(4*(1 + (m.choose k : ℝ) + m.choose (k+1))*exp (-c*n) + 32*ξ / p^k) ≤
          1/((k:ℝ)+1) ∧ 2^m * ε^(m-k) ≤ ξ := by
  obtain ⟨s,t,hs,hsr,ht,hl⟩ := stage_lengths hr₀ hr hc hd
  refine ⟨s,t,hs,hsr,ht,?_⟩
  intro C p g H hC hp _ hg hg' hH
  have hr' := hr₀.trans hr
  obtain ⟨B,hB,hroom⟩ := scaling_room hr' hc hp hg
  filter_upwards [scaling_cost d hr' ht hB hC] with ε hε
  obtain ⟨hε,hε',hcost⟩ := hε
  filter_upwards [hl,eventually_ge_atTop 1,stage_decay hc (352*(r+1) + 32*H)] with n hn hn' hdec
  let m := ⌊r*n⌋₊
  let k := ⌊s*n⌋₊
  let l := ⌊t*n⌋₊
  have hm : (m:ℝ) ≤ r*n := Nat.floor_le (by positivity)
  obtain ⟨hkm,hkl,hl',ha,hb⟩ := hn
  have hk : (k:ℝ) ≤ r*n := (Nat.cast_le.mpr (Nat.le_of_succ_le hkm)).trans hm
  obtain ⟨δ,hδ,ha',hb',hc'⟩ := hcost n m l hn' hm hl'
  have hw : 352*((k:ℝ)+1) + 32*H ≤ exp (c*n/2) := by
    have h1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn'
    linarith only [hk,h1,hdec,mul_le_mul_of_nonneg_left h1 (show 0 ≤ H by linarith)]
  obtain ⟨h₁,h₂⟩ := stage_room hc hp hg hg' hH (exp_pos _) (hroom n k hk) hw ha hb
  refine ⟨hkm,hkl,δ,exp (-B*n),hδ,exp_pos _,ha',hb',hc',exp_le_one_iff.mpr ?_,h₁,h₂,?_⟩
  · rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  · have hle : l ≤ m-k := Nat.le_sub_of_add_le' ((Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ hd) k).trans hkl)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε' hle)
      (by positivity : 0 ≤ (2:ℝ)^m)).trans hc'

end CentralTargetRates
