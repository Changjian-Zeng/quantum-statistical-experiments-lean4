import BlockDiagMemory.Basic
import QuantumCommon.RankLift

/-! # A single branch of a rank-constrained quantum instrument

Coordinates on the range reduce the branch to a k-dimensional state.
The decoder is trace preserving on the whole memory, including the
orthogonal complement of the coordinates used by the branch.
-/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- Embedding a smaller coordinate space by zero padding preserves Gram matrices. -/
private theorem padding {r k : ℕ} (h : r ≤ k) :
    ∃ P : Matrix (Fin k) (Fin r) ℂ, Pᴴ * P = 1 := by
  let e := Fin.castLEEmb h
  let P : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun i j => if e j = i then 1 else 0
  refine ⟨P, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · by_cases hij : i = j
    · subst j
      simp [P]
    · simp [P, hij, Ne.symm hij]
  · intro x _ hx
    simp [P, hx.symm]
  · simp

omit [DecidableEq ο] in
/-- A rank bound gives a k-row factor of exactly the same Gram matrix. -/
theorem factor_gram (K : Matrix ο ι ℂ) (k : ℕ) (h : K.rank ≤ k) :
    ∃ V : Matrix (Fin k) ι ℂ, Vᴴ * V = Kᴴ * K := by
  let S := LinearMap.range (Matrix.toEuclideanLin K)
  have hS : Module.finrank ℂ S ≤ k := by
    refine le_trans (le_of_eq ?_) h
    exact (K.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ο ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis).symm
  have hc (i : ι) : WithLp.toLp 2 (Kᵀ i) ∈ S := by
    refine ⟨WithLp.toLp 2 (Pi.single i 1), ?_⟩
    change WithLp.toLp 2 (K *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  let c : ι → S := fun i => ⟨WithLp.toLp 2 (Kᵀ i), hc i⟩
  let e := (stdOrthonormalBasis ℂ S).repr
  let V : Matrix (Fin (Module.finrank ℂ S)) ι ℂ := Matrix.of fun j i => (e (c i)) j
  have hg : Vᴴ * V = Kᴴ * K := by
    ext i j
    rw [← inner_matrix_col_col, ← inner_matrix_col_col]
    exact e.inner_map_map (c i) (c j)
  obtain ⟨P, hp⟩ := padding hS
  exact ⟨P * V, by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ,
    hp, Matrix.one_mul, hg]⟩

/-- Factor one Kraus operator through a k-dimensional quantum memory.
The trace-preserving decoder works simultaneously for all input matrices. -/
theorem factor_rank [Nonempty ο] (K : Matrix ο ι ℂ) (k : ℕ) (h : K.rank ≤ k) :
    ∃ (V : Matrix (Fin k) ι ℂ) (D : CPTPMap (Fin k) ο),
      Vᴴ * V = Kᴴ * K ∧ ∀ X : Matrix ι ι ℂ, D.apply (V * X * Vᴴ) = K * X * Kᴴ := by
  obtain ⟨V, hv⟩ := factor_gram K k h
  obtain ⟨D, _, hd⟩ := rank_lift V 1 (max 1 k) (fun _ => K) (le_max_left _ _)
    (fun _ => h.trans (le_max_right _ _)) (by simp [hv])
  exact ⟨V, D, hv, fun X => by simpa using hd X⟩

end QuantumCommon
