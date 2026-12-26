import PositiveCharacters.Drift
import PositiveCharacters.Weights

namespace PositiveCharacters

open Real

variable {T : Type*} [Fintype T] {F : (T → ℝ) → ℝ}

/-- Logarithmic form with explicit treatment of the coordinate projection. -/
theorem sub_weights (h : Character F) (d : DegreeOne F) (law : Sub F) :
    (∃ i : T, ∀ x, Strict x → F x = x i) ∨
    ∃ (i : T) (q : ℝ) (v : T → ℝ), 0 < q ∧ (∀ j, 0 ≤ v j) ∧
      (∑ j, v j) = 1 ∧ v i = 0 ∧ ∀ x, Strict x →
        log (F x) = log (x i) + q * (log (x i) - ∑ j, v j * log (x j)) := by
  classical
  obtain ⟨w,u,e,r⟩ := sub_form h d law
  by_cases at_one : ∃ i, w i = 1 ∧ ∀ j, j ≠ i → w j = 0
  · obtain ⟨i,hi,other⟩ := at_one
    refine .inl ⟨i,fun x hx => ?_⟩
    rw [(r x hx).1,Finset.prod_eq_single i]
    · rw [hi,Real.rpow_one]
    · intro j _ hj
      rw [other j hj, Real.rpow_zero]
    simp
  obtain ⟨i,q,v,p,n,b,k,g⟩ := pivot_one u e at_one
  exact .inr ⟨i,q,v,p,n,b,k,fun x hx => ((r x hx).2).trans (g (fun j => log (x j)))⟩

theorem tropical_weights (h : Character F) (d : DegreeZero F) (law : Tropical F) :
    (∀ x, Strict x → F x = 1) ∨
    ∃ (i : T) (q : ℝ) (v : T → ℝ), 0 < q ∧ (∀ j, 0 ≤ v j) ∧
      (∑ j, v j) = 1 ∧ v i = 0 ∧ ∀ x, Strict x →
        log (F x) = q * (log (x i) - ∑ j, v j * log (x j)) := by
  obtain ⟨w,u,e,r⟩ := tropical_form h d law
  by_cases z : w = 0
  · left
    intro x hx
    simp [(r x hx).1,z]
  obtain ⟨i,q,v,p,n,b,k,g⟩ := pivot_zero u e z
  exact .inr ⟨i,q,v,p,n,b,k,fun x hx => ((r x hx).2).trans (g (fun j => log (x j)))⟩

end PositiveCharacters
