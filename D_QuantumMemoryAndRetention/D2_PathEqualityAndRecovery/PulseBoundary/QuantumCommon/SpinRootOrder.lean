import QuantumCommon.SpinRoot

/-! Monotonicity of the right roots on the allowed interval. -/
namespace QuantumCommon

variable {c s r : ℝ} {h j m : ℕ}

theorem spin_roots (hc : 0 < c) (hs : 0 < s) (hh : m < h)
    (hg : c^2*m ≤ s^2*((h : ℝ) - m))
    (hr : 0 < r) (hw : c*r ≤ s) (he : spinBarrier c s h j m r) :
    (∀ i ≤ m, r ≤ spinRoot c s h j i ∧ c * spinRoot c s h j i ≤ s ∧
      spinBarrier c s h j i (spinRoot c s h j i)) ∧
    ∀ i k, i ≤ k → k ≤ m → spinRoot c s h j k ≤ spinRoot c s h j i := by
  have ok (i : ℕ) (hi : i ≤ m) : spinBarrier c s h j i r :=
    spin_interval hc hs hr hw (Nat.cast_le.mpr hi) he
  have bound (i : ℕ) (hi : i ≤ m) :
      r ≤ spinRoot c s h j i ∧ c * spinRoot c s h j i ≤ s ∧
        spinBarrier c s h j i (spinRoot c s h j i) := by
    obtain ⟨hb,hmax⟩ := spin_root_max hc hs (hi.trans_lt hh) (ok i hi)
    refine ⟨hmax _ (ok i hi), spin_root_cap hc hs (hi.trans_lt hh) ?_ hb, hb⟩
    have hi' : (i : ℝ) ≤ m := Nat.cast_le.mpr hi
    exact (mul_le_mul_of_nonneg_left hi' (sq_nonneg c)).trans (hg.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hi' _) (sq_nonneg s)))
  refine ⟨bound, ?_⟩
  intro i k hik hk
  have hi := hik.trans hk
  obtain ⟨hle,hcap,hbar⟩ := bound k hk
  apply (spin_root_max hc hs (hi.trans_lt hh) (ok i hi)).2
  exact spin_interval hc hs (hr.trans_le hle) hcap (Nat.cast_le.mpr hik) hbar

theorem spin_root_product (hc : 0 < c) (hs : 0 < s) (hh : m < h)
    (hg : c^2*m ≤ s^2*((h : ℝ) - m))
    (hr : 0 < r) (hw : c*r ≤ s) (he : spinBarrier c s h j m r) :
    r^m ≤ ∏ i ∈ Finset.range m, spinRoot c s h j i := by
  have hroot := (spin_roots hc hs hh hg hr hw he).1
  suffices aux : ∀ n ≤ m, r^n ≤ ∏ i ∈ Finset.range n, spinRoot c s h j i from
    aux m le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hn' := Nat.le_of_succ_le hn
    rw [pow_succ, Finset.prod_range_succ]
    exact mul_le_mul (ih hn') (hroot n hn').1 hr.le ((pow_pos hr _).le.trans (ih hn'))

end QuantumCommon
