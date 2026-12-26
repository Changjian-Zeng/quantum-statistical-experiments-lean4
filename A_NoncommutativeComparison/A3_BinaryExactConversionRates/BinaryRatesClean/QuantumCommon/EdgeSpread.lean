import QuantumCommon.EdgeSpreadPath

/-! An average of translates of a bounded profile with small tails cannot
keep a positive height at the origin along any unbounded subsequence,
unless every positive-weight translation fixes the origin. -/
namespace QuantumCommon
open Finset

theorem spread_rigid {ι : Type} [Fintype ι] (w d : ι → ℝ) (f : ℕ → ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hb : ∀ t, f 0 t ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t, R ≤ |t| → f 0 t ≤ ε)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {c : ℝ} (hc : 0 < c) (hl : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ≤ f n 0) :
    ∀ i, 0 < w i → d i = 0 := by
  intro i hi
  have heq (j : ι) (hj : 0 < w j) : d j = d i :=
    le_antisymm (spread_le hw hs hb ht he hc hl hj hi) (spread_le hw hs hb ht he hc hl hi hj)
  have hf (n : ℕ) (t : ℝ) : f n t = f 0 (t+n*d i) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [he]
      calc
        _ = ∑ j, w j * f n (t+d i) := by
          refine sum_congr rfl fun j _ => ?_
          rcases (hw j).eq_or_lt with hj | hj
          · rw [← hj,zero_mul,zero_mul]
          · rw [heq j hj]
        _ = _ := by
          rw [← sum_mul,hs,one_mul,ih,Nat.cast_succ]
          congr 1
          ring
  by_contra hn
  obtain ⟨R,hR⟩ := ht (c/2) (half_pos hc)
  have hd := abs_pos.mpr hn
  obtain ⟨N,hN⟩ := exists_nat_gt (R / |d i|)
  obtain ⟨n,hn',hc'⟩ := hl N
  have hfar : R ≤ |(n:ℝ)*d i| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact ((div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn'))).le
  rw [hf,zero_add] at hc'
  exact (half_lt_self hc).not_ge (hc'.trans (hR _ hfar))

theorem spread_vanish {ι : Type} [Fintype ι] (w d : ι → ℝ) (f : ℕ → ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hb : ∀ t, f 0 t ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t, R ≤ |t| → f 0 t ≤ ε)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {i : ι} (hi : 0 < w i) (hd : d i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, f n 0 < ε := by
  rw [Filter.eventually_atTop]
  by_contra! h
  exact hd (spread_rigid w d f hw hs hb ht he hε h i hi)

end QuantumCommon
