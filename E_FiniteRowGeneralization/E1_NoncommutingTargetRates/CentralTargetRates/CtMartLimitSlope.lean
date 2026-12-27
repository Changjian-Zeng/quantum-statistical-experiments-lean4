import QuantumCommon.Laws

namespace CentralTargetRates
open Real Finset Filter Topology

theorem exp_rate_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x^n ≤ exp (n*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp x]) _

theorem short_choose {m k : ℕ} (hk : k ≤ m) {a : ℝ} (ha : 0 < a) :
    (m.choose k : ℝ) ≤ exp ((m:ℝ) * a + ((m:ℝ)-k) * a⁻¹) := by
  have hb : a^(m-k) * (m.choose k : ℝ) ≤ (1+a)^m := by
    rw [add_pow]
    have hh := single_le_sum (s := range (m+1))
      (f := fun j => (1:ℝ)^j * a^(m-j) * (m.choose j : ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
    simpa only [one_pow,one_mul] using hh
  have hc : (1+a)^m ≤ exp (m*a) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _
  have hd := exp_rate_pow (inv_nonneg.mpr ha.le) (m-k)
  rw [Nat.cast_sub hk,inv_pow] at hd
  rw [exp_add]
  calc
    _ = (a^(m-k) * (m.choose k : ℝ)) * (a^(m-k))⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul (hb.trans hc) hd (by positivity) (exp_pos _).le

theorem stage_lengths {r₀ r c : ℝ} {d : ℕ}
    (hr₀ : 0 < r₀) (hr : r₀ < r) (hc : 0 < c) (hd : 0 < d) :
    ∃ s t : ℝ, r₀ < s ∧ s < r ∧ 0 < t ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌊r*n⌋₊
      let k := ⌊s*n⌋₊
      let l := ⌊t*n⌋₊
      k+1 ≤ m ∧ k + d*l ≤ m ∧ t*n/2 ≤ (l:ℝ) ∧
      (m.choose k : ℝ) ≤ exp (c*n/2) ∧ (m.choose (k+1) : ℝ) ≤ exp (c*n/2) := by
  let a := c/(8*r)
  have hr' := hr₀.trans hr
  have ha : 0 < a := by unfold a; positivity
  have ha' : a*r = c/8 := by unfold a; field_simp
  obtain ⟨s,hs,hsr⟩ := exists_between
    (show max r₀ (r - a*c/8) < r from max_lt hr (sub_lt_self _ (by positivity)))
  have h₀ := (max_lt_iff.mp hs).1
  have hsa := (max_lt_iff.mp hs).2
  have hs' := hr₀.trans h₀
  let t := (r-s)/d
  have ht : 0 < t := div_pos (sub_pos.mpr hsr) (Nat.cast_pos.mpr hd)
  have ht' : t*d = r-s := div_mul_cancel₀ _ (by positivity)
  refine ⟨s,t,h₀,hsr,ht,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/t)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*a⁻¹/c))] with n hn he
  let m := ⌊r*n⌋₊
  let k := ⌊s*n⌋₊
  let l := ⌊t*n⌋₊
  have hl : t*n/2 ≤ (l:ℝ) := by
    have h1 := (div_le_iff₀ ht).mp hn
    have h2 : t*n < (l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hl' : 1 ≤ l := Nat.one_le_cast.mp
    (show (1:ℝ) ≤ l by linarith [(div_le_iff₀ ht).mp hn])
  have hk : (k:ℝ) ≤ s*n := Nat.floor_le (by positivity)
  have hm : (m:ℝ) ≤ r*n := Nat.floor_le (by positivity)
  have hk' : s*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkl : k + d*l ≤ m := by
    apply Nat.le_floor
    push_cast
    have h1 : (l:ℝ) ≤ t*n := Nat.floor_le (by positivity)
    linarith only [hk,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d),
      congrArg (· * (n:ℝ)) ht']
  have hkm : k+1 ≤ m := le_trans (Nat.add_le_add_left (Nat.mul_pos hd hl') k) hkl
  have hbound (j : ℕ) (hkj : k ≤ j) (hjm : j ≤ m) : (m.choose j : ℝ) ≤ exp (c*n/2) := by
    refine (short_choose hjm ha).trans (exp_monotone ?_)
    have h1 : (m:ℝ) * a ≤ c/8*n := by
      rw [← ha']
      linarith only [mul_le_mul_of_nonneg_right hm ha.le]
    have h2 : (m:ℝ) - j ≤ a*c/8*n + 1 := by
      linarith only [hm,hk',mul_le_mul_of_nonneg_right hsa.le (Nat.cast_nonneg n),
        (Nat.cast_le.mpr hkj : (k:ℝ) ≤ j)]
    have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr ha.le)
    have h4 : (a*c/8*n + 1)*a⁻¹ = c/8*n + a⁻¹ := by field_simp
    rw [h4] at h3
    linarith only [h1,h3,(div_le_iff₀ hc).mp he]
  exact ⟨hkm,hkl,hl,hbound k le_rfl (by omega),hbound _ (by omega) hkm⟩

end CentralTargetRates
