import ProductCharacter
import PathFixed

noncomputable section
namespace TraceStates
open SingleSign
open scoped Classical

theorem fixed_powers {D : Type} [Fintype D] (p : D → ℂ) (k : ℕ) :
    fixedSum p (pathSwap (List.finRange k)) = ∑ i, p i ^ (k+1) := by
  classical
  rw [fixedSum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => fun _ => i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro i _ j _ e
    exact congrFun e none
  · intro x hx
    exact ⟨x none, Finset.mem_univ _, (path_constant k x (Finset.mem_filter.mp hx).2).symm⟩
  · intro i _
    simp

theorem fixed_moment {D : Type} [Fintype D] (p : D → ℂ) (h : ∑ i, p i = 1) (k : ℕ) :
    moment (productCharacter p h) (k+1) = ∑ i, p i ^ (k+1) :=
  fixed_powers p k

end TraceStates
#print axioms TraceStates.fixed_powers
#print axioms TraceStates.fixed_moment
