import QuantumSpectral.MomentIndependent
import QuantumSpectral.MomentSpan
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A finite support for a second moment, with size controlled by the complex
dimension of the space containing the original matrices. -/
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem moment_direction_le {β : Type} (S : Set (Mat β)) :
    vectorSpan ℂ S ≤ Submodule.span ℂ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem finite_moment_support {α β : Type} [Fintype β] {G : Set α}
    {R : α → Mat β} (hr : ∀ g ∈ G, (R g).IsHermitian)
    {P : Mat β} (hP : P ∈ convexHull ℝ (R '' G)) :
    ∃ F : Finset α, (F : Set α) ⊆ G ∧
      F.card ≤ Module.finrank ℂ (vectorSpan ℂ (R '' G)) + 1 ∧
      P ∈ convexHull ℝ (R '' (F : Set α)) := by
  classical
  obtain ⟨ι, fi, z, w, hz, hi, hw, one, total⟩ := eq_pos_convex_span_of_mem_convexHull hP
  have pick (i : ι) : ∃ g ∈ G, R g = z i := hz (mem_range_self i)
  choose g hg he using pick
  have herm (i) : (z i).IsHermitian := he i ▸ hr _ (hg i)
  have ind : AffineIndependent ℂ z := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra! h
      simp at one
    rw [affineIndependent_iff_linearIndependent_vsub _ _ i] at hi ⊢
    exact moment_independent (fun j => (herm j.val).sub (herm i)) hi
  have sub := vectorSpan_mono ℂ hz
  let F := Finset.univ.image g
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hg i
  · have le : F.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq Finset.card_univ
    exact le.trans (ind.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_mono sub) 1))
  · rw [← total]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) one (fun i _ => ?_)
    exact subset_convexHull ℝ _ ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i), he i⟩

theorem moment_sparse {d : ℕ} {G : Set (Space d)} {W : Submodule ℂ (Space d)}
    (hG : G ⊆ (W : Set (Space d))) {P : Mat (Fin d × Fin d)}
    (hP : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G)) :
    ∃ F : Finset (Space d), (F : Set (Space d)) ⊆ G ∧
      F.card ≤ (Module.finrank ℂ W)^2 + 1 ∧
      P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' (F : Set (Space d))) := by
  obtain ⟨F, sub, le, mem⟩ := finite_moment_support
    (fun g _ => (posSemidef_vecMulVec_self_star (flat g)).isHermitian) hP
  exact ⟨F, sub, le.trans (Nat.add_le_add_right
    ((Submodule.finrank_mono (moment_direction_le _)).trans (moment_rank_span hG)) 1), mem⟩

end QuantumSpectral
