import FactorialStep

noncomputable section
namespace FactorialRemainder

theorem ordered_bound {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    0 ≤ remainder n - remainder m ∧
    remainder n - remainder m ≤ 1/(8*(m:ℝ)^3) - 1/(8*(n:ℝ)^3) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hn : 0 < n := lt_of_lt_of_le hm h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨a,b⟩ := adjacent_bound hn
    have u := b.trans (cubic_drop hn')
    rw [Nat.cast_succ]
    constructor
    · linarith only [a,ih.1]
    · linarith only [u,ih.2]

theorem difference_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |remainder m - remainder n| ≤ 1/(8*(min (m:ℝ) (n:ℝ))^3) := by
  rcases le_total m n with h|h
  · obtain ⟨p,b⟩ := ordered_bound hm h
    rw [min_eq_left (by exact_mod_cast h),abs_sub_comm,abs_of_nonneg p]
    exact b.trans (sub_le_self _ (by positivity))
  · obtain ⟨p,b⟩ := ordered_bound hn h
    rw [min_eq_right (by exact_mod_cast h),abs_of_nonneg p]
    exact b.trans (sub_le_self _ (by positivity))

def commonTerm : ℝ := sSup (remainder '' Set.Ioi (0:ℕ))

theorem common_upper {n : ℕ} (hn : 0 < n) :
    ∀ z ∈ remainder '' Set.Ioi (0:ℕ), z ≤ remainder n + 1/(8*(n:ℝ)^3) := by
  rintro _ ⟨m,hm,rfl⟩
  rcases le_total m n with h|h
  · have a := (ordered_bound hm h).1
    exact (sub_nonneg.mp a).trans (le_add_of_nonneg_right (by positivity))
  · have b := (ordered_bound hn h).2
    have r := b.trans (sub_le_self _ (by positivity))
    exact (sub_le_iff_le_add'.mp r)

theorem factorial_estimate {n : ℕ} (hn : 0 < n) :
    |Real.log (n.factorial : ℝ) - (mainTerm n + commonTerm)| ≤ 1/(8*(n:ℝ)^3) := by
  have m : remainder n ∈ remainder '' Set.Ioi (0:ℕ) := ⟨n,hn,rfl⟩
  have p : remainder n ≤ commonTerm := le_csSup ⟨_,common_upper hn⟩ m
  have q : commonTerm ≤ remainder n + 1/(8*(n:ℝ)^3) :=
    csSup_le ⟨_,m⟩ (common_upper hn)
  unfold remainder at p q
  rw [abs_le]
  constructor
  · linarith only [q]
  · have h : 0 ≤ 1/(8*(n:ℝ)^3) := by positivity
    linarith only [p,h]

end FactorialRemainder