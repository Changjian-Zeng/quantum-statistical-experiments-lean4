import BinaryLower
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology
variable [LinearOrder I] {p : I → H → ℝ} {w : I → ℝ} {M : ℝ}

omit [Fintype I] in
theorem scale_common (v : I → ℝ) (e : Edge I) (k : I) (h : 0 ≤ M) :
    commonPart (fun i => M * v i) e k = M * commonPart v e k := by
  unfold commonPart
  split
  · rw [mul_zero]
  rw [mul_min_of_nonneg _ _ h,mul_min_of_nonneg _ _ h]

theorem bound_above [Nonempty I] (hp : table p) (hw : ∀ i, 0 ≤ w i)
    (hM : 0 ≤ M) (h : ∀ i, w i ≤ M) :
    |optimum (weighted w) (error (states p)) - pairSum (states p) w| ≤
      M * ∑ x, triple (fun i => p i x) := by
  obtain ⟨a,b⟩ := diagonal_additivity hp hw
  rw [abs_sub_comm,abs_of_nonneg a]
  refine b.trans ?_
  simp only [triple,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun k _ => ?_
  rw [← scale_common _ _ _ hM]
  exact common_mono (fun i => mul_le_mul_of_nonneg_right (h i) (hp.1 i x)) e k

theorem bound_below (hp : table p) (hw : ∀ i, 0 ≤ w i)
    (hM : 0 ≤ M) (h : ∀ i, M ≤ w i) :
    M * pairSum (states p) (fun _ => 1) ≤ pairSum (states p) w := by
  unfold pairSum
  simp_rw [diagonal_edge hp hw,diagonal_edge hp (fun _ => zero_le_one)]
  simp only [one_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x _ => ?_
  rw [mul_min_of_nonneg _ _ hM]
  exact min_le_min (mul_le_mul_of_nonneg_right (h _) (hp.1 _ _))
    (mul_le_mul_of_nonneg_right (h _) (hp.1 _ _))

theorem weights_above [Nonempty I] (hp : table p) (h : ∀ i x, 0 < p i x)
    {r : ℝ} (gap : overlapGap p r) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hM : 0 ≤ M) (u : ∀ i, w i ≤ M) :
    |optimum (weighted w) (error (copies (states p) n)) - pairSum (copies (states p) n) w| ≤
      M * (count I * exp (-r*n)) := by
  rw [words_eq]
  refine (bound_above (words_table hp n) hw hM u).trans (mul_le_mul_of_nonneg_left ?_ hM)
  unfold triple
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _e : Edge I, ∑ _k : I, exp (-r*n) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => triple_power h gap n e k
    _ = _ := by simp [count,mul_assoc]

theorem weights_below (hp : table p) (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hM : 0 ≤ M) (h : ∀ i, M ≤ w i) :
    M * pairSum (copies (states p) n) (fun _ => 1) ≤ pairSum (copies (states p) n) w := by
  rw [words_eq]
  exact bound_below (words_table hp n) hw hM h

theorem absorb {a b c m : ℝ} (h : b < a) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, c * exp (-a*n) ≤ m * exp (-b*n) := by
  have r : exp (b-a) < 1 := exp_lt_one_iff.mpr (sub_neg.mpr h)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le r
  have t' : Tendsto (fun n : ℕ => c * exp (b-a)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul c
  filter_upwards [t'.eventually_lt_const hm] with n hn
  rw [← exp_nat_mul] at hn
  calc
    _ = c * exp (n * (b-a)) * exp (-b*n) := by
      rw [mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (exp_pos _).le

end MultipleDecisions
