import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Compactness of finite dimensional convex hulls by a finite union of mixture spaces. -/
namespace QuantumSpectral
open Set

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

theorem compact_hull {U : Set E} (ku : IsCompact U) : IsCompact (convexHull ℝ U) := by
  classical
  let weights (k : ℕ) : Set (Fin k → ℝ) :=
    Icc 0 1 ∩ {w | (∑ i, w i) = 1}
  have compact_weights (k : ℕ) : IsCompact (weights k) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let mix (k : ℕ) (p : (Fin k → ℝ) × (Fin k → E)) := ∑ i, p.1 i • p.2 i
  let M (k : ℕ) : Set E :=
    mix k '' (weights k ×ˢ ((univ : Set (Fin k)).pi fun _ => U))
  have compact (k : ℕ) : IsCompact (M k) := by
    apply ((compact_weights k).prod (isCompact_univ_pi fun _ => ku)).image
    unfold mix
    fun_prop
  suffices eq : convexHull ℝ U = ⋃ k : Fin (Module.finrank ℝ E + 2), M k.val by
    rw [eq]
    exact isCompact_iUnion fun k => compact k.val
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ι,fi,z,w,hz,ind,pos,one,total⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have card : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
      ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let k : Fin (Module.finrank ℝ E + 2) := ⟨Fintype.card ι, Nat.lt_succ_of_le card⟩
    let e : Fin k.val ≃ ι := (Fintype.equivFin ι).symm
    refine mem_iUnion.mpr ⟨k,(w ∘ e,z ∘ e),⟨?_,?_⟩,?_⟩
    · refine ⟨⟨fun i => (pos _).le, fun i => ?_⟩,(e.sum_comp w).trans one⟩
      exact (Finset.single_le_sum (f := w) (fun j _ => (pos j).le)
        (Finset.mem_univ (e i))).trans_eq one
    · exact fun i _ => hz ⟨e i,rfl⟩
    · exact (e.sum_comp (fun i => w i • z i)).trans total
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩
    exact (convex_convexHull ℝ U).sum_mem (fun i _ => hw.1.1 i) hw.2
      (fun i _ => subset_convexHull ℝ U (hz i (mem_univ i)))

end QuantumSpectral
