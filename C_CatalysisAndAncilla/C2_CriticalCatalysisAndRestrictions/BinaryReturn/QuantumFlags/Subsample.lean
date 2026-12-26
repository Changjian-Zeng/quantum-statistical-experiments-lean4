import QuantumFlags.CommonChannel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A restriction to distinct coordinates of a product law has the
same product law on those coordinates. -/
namespace QuantumFlags

variable {A B : Type} [Fintype A] [Fintype B]

private theorem prod_on_image (e : B ↪ A) (f : A → ℝ)
    (one : ∀ j, j ∉ Set.range e → f j = 1) : (∏ j, f j) = ∏ i, f (e i) := by
  rw [← Finset.prod_map (Finset.univ : Finset B) e f]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => one j ?_
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem subsample [DecidableEq A] [DecidableEq B] (e : B ↪ A)
    (a : Fin 4 → ℝ) (ha : ∑ i, a i = 1) (y : B → Fin 4) :
    (∑ x : A → Fin 4, (∏ j, a (x j)) *
      (if (fun i => x (e i)) = y then 1 else 0)) = ∏ i, a (y i) := by
  classical
  let g := Function.extend e (fun i z => if z = y i then (1 : ℝ) else 0)
    (fun _ _ => 1)
  have on_image (i : B) (z : Fin 4) : g (e i) z = if z = y i then 1 else 0 := by
    simp [g, e.injective.extend_apply]
  have outside (j : A) (hj : j ∉ Set.range e) (z : Fin 4) : g j z = 1 := by
    simp [g, show ¬ ∃ i, e i = j from hj]
  have indicator (x : A → Fin 4) :
      (if (fun i => x (e i)) = y then (1 : ℝ) else 0) = ∏ j, g j (x j) := by
    rw [prod_on_image e _ (fun j hj => outside j hj (x j))]
    by_cases h : (fun i => x (e i)) = y
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun i _ => by rw [on_image, ite_eq_left (congrFun h i)]).symm
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [on_image, ite_eq_right hi])).symm
  simp_rw [indicator, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j z => a z * g j z)]
  rw [prod_on_image e _ (by intro j hj; simp [outside j hj, ha])]
  simp [on_image]

end QuantumFlags
