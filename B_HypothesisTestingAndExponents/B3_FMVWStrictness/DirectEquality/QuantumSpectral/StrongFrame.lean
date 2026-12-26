import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

namespace QuantumSpectral

open Module Set

/-- A compact spanning family contains a basis whose coordinates have modulus
at most one on the entire family. -/
theorem compact_frame {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (z : K → E) (hz : Continuous z) (hs : Submodule.span ℂ (Set.range z) = ⊤) :
    ∃ p : Fin (Module.finrank ℂ E) → K, ∀ x : K,
      ∃ c : Fin (Module.finrank ℂ E) → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
        z x = ∑ i, c i • z (p i) := by
  classical
  obtain ⟨ι, a, _, hsp, hli⟩ := exists_linearIndependent' ℂ z
  let b := Basis.mk hli (hsp.trans hs).ge
  let _ : Finite ι := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℂ E)
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Module.finrank ℂ E
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let B := b.reindex e
  let q := a ∘ e.symm
  have hq : z ∘ q = ⇑B := by
    funext i
    simp [B, b, q]
  let D (p : Fin d → K) := ‖B.det (z ∘ p)‖
  have hc : Continuous D := by
    have cm : Continuous (fun p : Fin d → K => B.toMatrix (z ∘ p)) := by
      apply continuous_matrix
      intro i j
      exact (B.coord i).continuous_of_finiteDimensional.comp (hz.comp (continuous_apply j))
    exact cm.matrix_det.norm
  obtain ⟨p, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨q, mem_univ q⟩ hc.continuousOn
  have hpos : 0 < ‖B.det (z ∘ p)‖ := by
    have h : 0 < D q := by simp [D, hq, Basis.det_self]
    exact h.trans_le (hmax (mem_univ q))
  obtain ⟨hi, ht⟩ := B.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos))
  let C := Basis.mk hi ht.ge
  refine ⟨p, fun x => ⟨fun i => C.coord i (z x), fun i => ?_, ?_⟩⟩
  · have hu := congrArg (fun f : E →ₗ[ℂ] ℂ => f (z x))
      (B.det_smul_mk_coord_eq_det_update hi ht.ge i)
    change B.det (z ∘ p) * C.coord i (z x) = B.det (Function.update (z ∘ p) i (z x)) at hu
    rw [← Function.comp_update] at hu
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one, ← norm_mul, hu]
    exact hmax (mem_univ (Function.update p i x))
  · simpa only [C, Basis.coord_apply, Basis.coe_mk, Function.comp_apply] using
      (C.sum_repr (z x)).symm

end QuantumSpectral
