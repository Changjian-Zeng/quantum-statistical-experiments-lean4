import PrefixDistance

noncomputable section
namespace ExteriorPowers
open Real

theorem sum_log_bound {D : Type} [Fintype D] [Nonempty D] {x y : D → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) {δ : ℝ}
    (h : ∀ i, |log (x i) - log (y i)| ≤ δ) :
    |log (∑ i, x i) - log (∑ i, y i)| ≤ δ := by
  have bound {a b : D → ℝ} (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
      (le : ∀ i, log (a i) - log (b i) ≤ δ) :
      log (∑ i, a i) - log (∑ i, b i) ≤ δ := by
    have sa : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => pa i) Finset.univ_nonempty
    have sb : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => pb i) Finset.univ_nonempty
    rw [sub_le_iff_le_add, ← exp_le_exp, exp_log sa, exp_add, exp_log sb, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have e := exp_le_exp.mpr (sub_le_iff_le_add.mp (le i))
    rwa [exp_log (pa i), exp_add, exp_log (pb i)] at e
  rw [abs_le]
  refine ⟨?_, bound px py (fun i => (abs_le.mp (h i)).2)⟩
  rw [neg_le, neg_sub]
  apply bound py px
  intro i
  rw [← neg_sub, ← neg_le]
  exact (abs_le.mp (h i)).1

theorem initial_sum_bound {d : ℕ} [Nonempty (Fin d)] {x y : Fin d → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) {δ : ℝ}
    (h : ∀ k (hk : k ≤ d), |log (initial x k hk) - log (initial y k hk)| ≤ δ) :
    |log (∑ i, x i) - log (∑ i, y i)| ≤ 2 * δ :=
  sum_log_bound px py (initial_distance px py h)

end ExteriorPowers
#print axioms ExteriorPowers.sum_log_bound
#print axioms ExteriorPowers.initial_sum_bound
