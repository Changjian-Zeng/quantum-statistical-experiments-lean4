import ChIterate

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

variable {d : ℕ} {c : ℕ → ℝ[X]}

theorem sharp_values (h : Smooth m L d c) (he : Cleared K L 0 c)
    (hs : s < L) {t : ℕ} (ht : s ≤ t) (hk : t ≤ K) :
    (c s).eval (t:ℝ) = ite (t = s) 1 0 := by
  by_cases ht' : t = s
  · subst t
    have hx := congrArg (Polynomial.eval (s:ℝ)) h.total
    rw [eval_finsetSum,eval_one,sum_eq_single s] at hx
    · rw [eval_mul,bin_nat,Nat.choose_self,Nat.cast_one,one_mul] at hx
      simpa only [ite_true] using hx
    · intro b _ hne
      rw [eval_mul,bin_nat]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [he b (by omega) s (by omega) hk,mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hgt,Nat.cast_zero,zero_mul]
    · simp [show s < L+1 by omega]
  rw [ite_eq_right ht',he s hs t (by omega) hk]

theorem cap_tail (hK : 0 < K) (hm : K ≤ m) (hs : s ≤ K) :
    (4:ℝ)^s*((1+1/4)^K*(1/2)^(FilterRounds m K)) ≤ exp (-20*K*ScaleLog m K) := by
  have h1 : (4:ℝ) ≤ exp 3 := by linarith [add_one_le_exp 3]
  have h2 : (1:ℝ)+1/4 ≤ exp (1/4) := by linarith [add_one_le_exp (1/4)]
  have h3 : (1:ℝ)/2 ≤ exp (-(1/2)) := by linarith [add_one_le_exp (-(1/2))]
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 s)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 K)
      (pow_le_pow_left₀ (by norm_num) h3 (FilterRounds m K)) (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  have h4 : 100*(K:ℝ)*ScaleLog m K ≤ FilterRounds m K := Nat.le_ceil _
  have hs' : (s:ℝ) ≤ K := by exact_mod_cast hs
  have h5 := mul_le_mul_of_nonneg_left (scale_log hK hm) (Nat.cast_nonneg (α := ℝ) K)
  linarith [Nat.cast_nonneg (α := ℝ) K]

theorem chebyshev_selector (hK : 0 < K) (hm : 2*K ≤ m) :
    ∃ c : ℕ → ℝ[X], Selector m K (K/3) c := by
  have hk : K ≤ m := by omega
  obtain ⟨a,ha,hb⟩ := start_rounds hK hm (by omega : K/3 < K) (FilterRounds m K)
  obtain ⟨c,hc,hw,he⟩ := clear_rounds hk (by omega : K/3 ≤ K) (le_refl K)
    ha (by positivity) hb (by intro i _ t h ht; omega)
  refine ⟨c,hc.total,hc.pos,fun _ hs _ ht hu => sharp_values hc he hs ht hu,?_,?_⟩
  · intro s hs t ht hu
    have hs' : s ≤ K := by omega
    have htt : (s:ℝ) ≤ t := (Nat.cast_le.mpr hs').trans ht
    exact (le_mul_of_one_le_left (hc.pos _ hs.le t htt hu) (bin_one_le _ htt)).trans
      ((hw _ hs _ ht hu).trans (cap_tail hK hk hs'))
  intro s hs
  exact (Nat.cast_le.mpr (hc.deg _ hs)).trans (filter_cost hK hm)

theorem selector_effects {c : ℕ → ℝ[X]} (h : Selector m K L c)
    (hm : 2*K ≤ m) {s : ℕ} (hs : s ≤ L) :
    (∀ t : ℝ, s ≤ t → t ≤ m → 0 ≤ (SelectP m K * c s).eval t) ∧
    (SelectP m K * c s).natDegree ≤ K + (c s).natDegree ∧
    (s < L → s < K → (SelectP m K * c s).eval (s:ℝ) = 1) := by
  refine ⟨fun t ht hu => ?_,natDegree_mul_le.trans
    (Nat.add_le_add_right (select_degree m K).2 _),?_⟩
  · rw [eval_mul]
    exact mul_nonneg (select_bound hm ((Nat.cast_nonneg s).trans ht) hu).2.1
      (h.pos _ hs t ht hu)
  intro hl hk
  rw [eval_mul,select_low hk,h.exact_low s hl s le_rfl hk.le,ite_eq_left rfl,mul_one]

end ChebyshevSelector
