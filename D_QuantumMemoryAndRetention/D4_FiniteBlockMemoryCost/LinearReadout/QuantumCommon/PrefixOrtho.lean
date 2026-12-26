import QuantumCommon.PrefixOrder

/-! Unit vectors resolving the identity give projections on every subset. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

theorem prefix_ortho (x : Fin d → F → ℂ) (hx : ∑ k, vecProj (x k) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (i j : Fin d) (h : i ≠ j) :
    star (x i) ⬝ᵥ x j = 0 := by
  have hs : (∑ k, ‖star (x i) ⬝ᵥ x k‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [← dotProduct_vecProj_mulVec]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hx, Matrix.one_mulVec,
      star_dotProduct_self_eq_sum_norm_sq, nx]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    star_dotProduct_self_eq_sum_norm_sq, nx, Complex.ofReal_one, norm_one, one_pow,
    add_eq_right] at hs
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hs j
    (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)
  simpa using h'

theorem prefix_orthogonal_sum (x : Fin d → F → ℂ) (hx : ∑ k, vecProj (x k) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (s : Finset (Fin d)) :
    let P := ∑ i ∈ s, vecProj (x i)
    P.PosSemidef ∧ P * P = P ∧ (∀ i ∈ s, P *ᵥ x i = x i) ∧
      ∀ i ∉ s, P *ᵥ x i = 0 := by
  intro P
  have h0 (i j : Fin d) (h : i ≠ j) : vecProj (x i) *ᵥ x j = 0 := by
    rw [vecProj, Matrix.vecMulVec_mulVec, prefix_ortho x hx nx i j h]
    ext k
    simp
  have hf (i) (hi : i ∈ s) : P *ᵥ x i = x i := by
    rw [show P = ∑ k ∈ s, vecProj (x k) from rfl, Matrix.sum_mulVec,
      Finset.sum_eq_single_of_mem i hi (fun j _ hj => h0 j i hj),
      vecProj, Matrix.vecMulVec_mulVec, star_dotProduct_self_eq_sum_norm_sq, nx]
    ext k
    simp
  refine ⟨Matrix.posSemidef_sum _ fun _ _ => vecProj_posSemidef _, ?_, hf, fun i hi => ?_⟩
  · change P * (∑ k ∈ s, vecProj (x k)) = ∑ k ∈ s, vecProj (x k)
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [vecProj, Matrix.mul_vecMulVec, hf k hk]
  · unfold P
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun j hj => h0 j i (fun e => hi (e ▸ hj))

end QuantumCommon
