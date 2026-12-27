import NcRepInverse

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Matrix.Norms.Operator
variable {T S : Type} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}

scoped notation "Rep" => (fun {T : Type} (p : T → (Unit ⊕ T) → ℝ) =>
  Matrix.of fun i j => p i (Sum.inr j))
scoped notation "Fail" => (fun {T : Type} (p : T → (Unit ⊕ T) → ℝ) (i : T) =>
  p i (Sum.inl ()))

omit [DecidableEq T] in
theorem rep_sum (hs : ∀ i, ∑ a, p i a = 1) (i : T) :
    Fail p i + ∑ j, Rep p i j = 1 := by
  specialize hs i
  rw [Fintype.sum_sum_type,Fintype.sum_unique] at hs
  exact hs

theorem rep_missing (hs : ∀ i, ∑ a, p i a = 1)
    (hd : ∀ i, 1 - e ≤ p i (.inr i)) (i : T) :
    Fail p i + ∑ j ∈ univ.erase i, Rep p i j ≤ e := by
  have h := rep_sum hs i
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have hi : 1 - e ≤ Rep p i i := hd i
  linarith

theorem rep_dist (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (he : 0 ≤ e) (hd : ∀ i, 1 - e ≤ p i (.inr i)) :
    ‖Rep p - 1‖ ≤ 2 * e ∧ ∀ i, Fail p i ≤ e := by
  have hn (i : T) : 0 ≤ ∑ j ∈ univ.erase i, Rep p i j := sum_nonneg fun _ _ => hp _ _
  refine ⟨rep_norm_le (by positivity) fun i => ?_,fun i =>
    (le_add_of_nonneg_right (hn i)).trans (rep_missing hs hd i)⟩
  rw [← add_sum_erase _ _ (mem_univ i), Matrix.sub_apply,Matrix.one_apply_eq]
  have h := rep_sum hs i
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have hi : 1 - e ≤ Rep p i i := hd i
  have hf : 0 ≤ Fail p i := hp _ _
  have heq : (∑ j ∈ univ.erase i, |(Rep p - 1) i j|) = ∑ j ∈ univ.erase i, Rep p i j := by
    refine sum_congr rfl fun j hj => ?_
    rw [Matrix.sub_apply,one_apply_ne (ne_of_mem_erase hj).symm,sub_zero]
    exact abs_of_nonneg (hp i (.inr j))
  rw [heq,abs_of_nonpos (by linarith [hn i] : Rep p i i - 1 ≤ 0)]
  linarith

end NoncommutingTargetRates
