import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Integer cumulative masses of a shifted and an unshifted binomial count.
Both use a common denominator of 15^29. The inequalities hold strictly up
to the largest source count and become equalities at and above that count. -/

namespace QuantumFlags

def binomialMass (n a b shift k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n+1),
    if j + shift ≤ k then n.choose j * a^j * b^(n-j) else 0

def sourceCount (k : ℕ) : ℕ := 15 * binomialMass 28 4 11 14 k
def targetCount (k : ℕ) : ℕ := binomialMass 29 11 4 0 k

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

private def strictCuts : ℕ → Bool
  | 0 => true
  | i+1 => strictCuts i &&
      decide (15 * prefixMass 28 4 11 14 i 29 < prefixMass 29 11 4 0 i 30)

private theorem strictCuts_sound {m k : ℕ} (checked : strictCuts m = true) (hk : k < m) :
    sourceCount k < targetCount k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [strictCuts, Bool.and_eq_true] at checked
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
    · unfold sourceCount targetCount
      rw [binomialMass_prefix, binomialMass_prefix]
      exact of_decide_eq_true checked.2
    · exact ih checked.1 hlt

private theorem strictCuts_checked : strictCuts 42 = true := by decide +kernel

theorem count_cuts_strict (k : ℕ) (hk : k < 42) : sourceCount k < targetCount k :=
  strictCuts_sound strictCuts_checked hk

private theorem binomialMass_full (n a b shift k l : ℕ)
    (hk : n + shift ≤ k) (hl : n + shift ≤ l) :
    binomialMass n a b shift k = binomialMass n a b shift l := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [ite_eq_left (show j + shift ≤ k by omega), ite_eq_left (show j + shift ≤ l by omega)]

theorem count_cuts_normalized (k : ℕ) (hk : 42 ≤ k) :
    sourceCount k = 15^29 ∧ targetCount k = 15^29 := by
  unfold sourceCount targetCount
  rw [binomialMass_full 28 4 11 14 k 42 hk le_rfl,
      binomialMass_full 29 11 4 0 k 42 (by omega) (by decide),
      binomialMass_prefix, binomialMass_prefix]
  decide +kernel

theorem count_cuts (k : ℕ) : sourceCount k ≤ targetCount k := by
  rcases lt_or_ge k 42 with h | h
  · exact (count_cuts_strict k h).le
  · obtain ⟨hs, ht⟩ := count_cuts_normalized k h
    exact (hs.trans ht.symm).le

end QuantumFlags
