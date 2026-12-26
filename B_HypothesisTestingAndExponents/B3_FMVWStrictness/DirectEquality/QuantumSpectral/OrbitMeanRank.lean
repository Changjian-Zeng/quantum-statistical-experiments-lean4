import QuantumSpectral.OrbitFlat
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Column spaces of convex combinations of orbit moments. -/
namespace QuantumSpectral
open Matrix

theorem orbit_rank {d : ℕ} {G : Set (Space d)} {W : Submodule ℂ (Space d)}
    (hGW : G ⊆ (W : Set (Space d))) {P : Mat (Fin d × Fin d)}
    (hP : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G)) :
    P.rank ≤ Module.finrank ℂ W := by
  let V := W.map (flatLinear d).toLinearMap
  have cv : Convex ℝ {X : Mat (Fin d × Fin d) | ∀ j, X.col j ∈ V} := by
    intro X hx Y hy a b _ _ _ j
    exact V.add_mem (V.smul_of_tower_mem a (hx j)) (V.smul_of_tower_mem b (hy j))
  have mem : ∀ j, P.col j ∈ V := by
    apply convexHull_min _ cv hP
    rintro _ ⟨g, hg, rfl⟩ j
    have h : flat g ∈ V := ⟨g, hGW hg, rfl⟩
    have eq : (vecMulVec (flat g) (star (flat g))).col j = star (flat g) j • flat g := by
      funext i
      exact mul_comm _ _
    rw [eq]
    exact V.smul_mem _ h
  rw [Matrix.rank_eq_finrank_span_cols, ← (flatLinear d).finrank_map_eq W]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))

end QuantumSpectral
