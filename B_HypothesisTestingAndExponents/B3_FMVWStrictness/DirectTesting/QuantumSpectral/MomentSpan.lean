import QuantumSpectral.OrbitFlat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The dimension of a span of second moments. -/
namespace QuantumSpectral
open Matrix Set

variable {d : ℕ}

/-- Pairing the vectors of a basis in both orders spans all second moments. -/
theorem moment_span (W : Submodule ℂ (Space d)) :
    Module.finrank ℂ (Submodule.span ℂ
      ((fun g => vecMulVec (flat g) (star (flat g))) '' (W : Set (Space d)))) ≤
    (Module.finrank ℂ W)^2 := by
  let k := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let f (p : Fin k × Fin k) := vecMulVec (flat (b p.1).val) (star (flat (b p.2).val))
  let V := Submodule.span ℂ (range f)
  have full (x : W) : x ∈ Submodule.span ℂ (range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  have right (i : Fin k) (y : W) :
      vecMulVec (flat (b i).val) (star (flat y.val)) ∈ V := by
    have hy := full y
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact Submodule.subset_span ⟨(i,j),rfl⟩
    | zero =>
      rw [show flat (0 : W).val = 0 from rfl, star_zero, vecMulVec_zero]
      exact V.zero_mem
    | add _ _ _ _ ha hb =>
      rw [Submodule.coe_add, flat_add, star_add, vecMulVec_add]
      exact V.add_mem ha hb
    | smul c _ _ ha =>
      rw [Submodule.coe_smul_of_tower, flat_smul, star_smul, vecMulVec_smul]
      exact V.smul_mem _ ha
  have both (x y : W) : vecMulVec (flat x.val) (star (flat y.val)) ∈ V := by
    have hx := full x
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact right i y
    | zero =>
      rw [show flat (0 : W).val = 0 from rfl, zero_vecMulVec]
      exact V.zero_mem
    | add _ _ _ _ ha hb =>
      rw [Submodule.coe_add, flat_add, add_vecMulVec]
      exact V.add_mem ha hb
    | smul c _ _ ha =>
      rw [Submodule.coe_smul_of_tower, flat_smul, smul_vecMulVec]
      exact V.smul_mem _ ha
  have h : Module.finrank ℂ V ≤ k^2 := by
    simpa only [V, Set.finrank, Fintype.card_prod, Fintype.card_fin, pow_two] using
      (finrank_range_le_card (R := ℂ) f)
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans h
  rintro _ ⟨g,hg,rfl⟩
  exact both ⟨g,hg⟩ ⟨g,hg⟩

theorem moment_rank_span {G : Set (Space d)} {W : Submodule ℂ (Space d)}
    (hG : G ⊆ (W : Set (Space d))) :
    Module.finrank ℂ (Submodule.span ℂ ((fun g => vecMulVec (flat g) (star (flat g))) '' G)) ≤
      (Module.finrank ℂ W)^2 :=
  (Submodule.finrank_mono (Submodule.span_mono (image_mono hG))).trans (moment_span W)

end QuantumSpectral
