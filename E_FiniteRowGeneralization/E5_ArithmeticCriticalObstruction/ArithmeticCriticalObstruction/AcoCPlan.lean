import AcoCIntervals

namespace ArithmeticCriticalObstruction
open Finset

theorem coupling {p q n : ℕ} (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q)
    (hf : feasible p q n) :
    ∃ w : Word n → Word n → Finset (Fin n) → ℝ,
      (∀ x y s, 0 ≤ w x y s) ∧
      (∀ x, ∑ y, ∑ s, w x y s = 1) ∧
      (∀ y s, ∑ x, w x y s = if s ⊆ spots y then retention y s else 0) ∧
      (∀ x y s, w x y s ≠ 0 →
        weight ((p:ℝ)/q) x = weight ((p:ℝ)/q) y ∧ s ⊆ spots y ∧ s.card ≤ free x) := by
  classical
  let W := fun x : Word n => weight ((p:ℝ)/q) x
  let C := fun x : Word n => univ.filter (fun y => W x = W y)
  have hc (x) : x ∈ C x := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have he (x y) (h : W x = W y) : C x = C y := by unfold C; rw [h]
  let w := fun x y s => if W x = W y then intervals (C x) x (y,s) else 0
  refine ⟨w,?_,?_,?_,?_⟩
  · intro x y s
    unfold w
    split
    · exact intervals_nonneg _ _ _
    exact le_rfl
  · intro x
    refine Eq.trans ?_ (intervals_row (C x) (hc x))
    unfold C w
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : W x = W y <;> simp [h,C]
  · intro y s
    refine Eq.trans ?_ (intervals_col (C y) (hc y) s)
    unfold C
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    change w x y s = if W y = W x then intervals (C y) x (y,s) else 0
    unfold w
    by_cases h : W x = W y
    · rw [ite_eq_left h,ite_eq_left h.symm,he x y h]
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  intro x y s h
  unfold w at h
  split at h
  · next hxy =>
      refine ⟨hxy,intervals_support hq hlo hhi hf (C x) ?_ (hc x)
        (mem_filter.mpr ⟨mem_univ _,hxy⟩) h⟩
      intro a ha b hb
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hb.symm⟩
  contradiction

end ArithmeticCriticalObstruction
