import QuantumFlags.MaskCriterion
import QuantumFlags.GeneralForward

namespace QuantumFlags

def wideSource (k : ℕ) : ℕ := 225 * binomialMass 50 4 11 25 k
def wideTarget (k : ℕ) : ℕ := binomialMass 52 11 4 0 k

/-- Linear recursion with factorial quotients avoids reducing Pascal recursion. -/
private def prefixMass (n a b shift k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixMass n a b shift k j +
      if j + shift ≤ k then
        n.factorial / (j.factorial * (n-j).factorial) * a^j * b^(n-j)
      else 0

private theorem binomialMass_prefix (n a b shift k : ℕ) :
    binomialMass n a b shift k = prefixMass n a b shift k (n+1) := by
  have aux (m : ℕ) (hm : m ≤ n+1) :
      (∑ j ∈ Finset.range m,
        if j + shift ≤ k then n.choose j * a^j * b^(n-j) else 0) =
          prefixMass n a b shift k m := by
    induction m with
    | zero => simp [prefixMass]
    | succ j ih =>
      rw [Finset.sum_range_succ, prefixMass, ih (by omega),
        Nat.choose_eq_factorial_div_factorial (show j ≤ n by omega)]
  exact aux (n+1) le_rfl

private def wideStrict : ℕ → Bool
  | 0 => true
  | i+1 => wideStrict i &&
      decide (225 * prefixMass 50 4 11 25 i 51 < prefixMass 52 11 4 0 i 53)

private theorem wideStrict_sound {m k : ℕ} (checked : wideStrict m = true) (hk : k < m) :
    wideSource k < wideTarget k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [wideStrict, Bool.and_eq_true] at checked
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
    · unfold wideSource wideTarget
      rw [binomialMass_prefix, binomialMass_prefix]
      exact of_decide_eq_true checked.2
    · exact ih checked.1 hlt

private theorem wideStrict_checked : wideStrict 75 = true := by decide +kernel

theorem wide_cuts_strict (k : ℕ) (hk : k < 75) : wideSource k < wideTarget k :=
  wideStrict_sound wideStrict_checked hk

private theorem binomialMass_full (n a b shift k l : ℕ)
    (hk : n + shift ≤ k) (hl : n + shift ≤ l) :
    binomialMass n a b shift k = binomialMass n a b shift l := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [ite_eq_left (show j + shift ≤ k by omega), ite_eq_left (show j + shift ≤ l by omega)]

theorem wide_cuts_normalized (k : ℕ) (hk : 75 ≤ k) :
    wideSource k = 15^52 ∧ wideTarget k = 15^52 := by
  unfold wideSource wideTarget
  rw [binomialMass_full 50 4 11 25 k 75 hk le_rfl,
      binomialMass_full 52 11 4 0 k 75 (by omega) (by decide),
      binomialMass_prefix, binomialMass_prefix]
  decide +kernel

theorem wide_cuts (k : ℕ) : wideSource k ≤ wideTarget k := by
  rcases lt_or_ge k 75 with h | h
  · exact (wide_cuts_strict k h).le
  · obtain ⟨hs, ht⟩ := wide_cuts_normalized k h
    exact (hs.trans ht.symm).le


theorem channel_of_cuts (n m c : ℕ) (eq : 15^m = c * 15^(n+n))
    (cuts : ∀ k, c * binomialMass (n+n) 4 11 n k ≤ binomialMass m 11 4 0 k) :
    Copies sourceLeft sourceRight (target P) (target Q) (n+n) m := by
  obtain ⟨g,hg,fit,src,tgt⟩ := masks_of_cuts (n+n) m n c eq cuts
  exact forward_from_masks n m g hg fit src tgt

theorem wide_gain : Copies sourceLeft sourceRight (target P) (target Q) 50 52 :=
  channel_of_cuts 25 52 225 (by decide) wide_cuts

end QuantumFlags
