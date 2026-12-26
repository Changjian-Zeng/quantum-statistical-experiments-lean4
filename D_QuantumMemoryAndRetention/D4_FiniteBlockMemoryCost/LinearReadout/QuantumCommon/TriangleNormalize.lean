import QuantumCommon.TriangleWeighted

/-! Real column normalization retains a uniform comparison of weighted sums. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F : Type} [Fintype F] {d : ℕ}

omit [Fintype F] in
private theorem triangle_scale (v : F → ℂ) (g : ℝ) (hg : 32/33 ≤ g) :
    vecProj v ≤ (((33/32:ℝ)^2:ℝ):ℂ) • vecProj ((g:ℂ) • v) := by
  have he : vecProj ((g:ℂ) • v) = ((g^2:ℝ):ℂ) • vecProj v := by
    ext r s
    simp [vecProj_apply]
    ring
  have h : 1 ≤ (33/32:ℝ)^2 * g^2 := by
    nlinarith [sq_nonneg (g - 32/33)]
  have hc : (1:ℂ) ≤ (((33/32:ℝ)^2:ℝ):ℂ) * ((g^2:ℝ):ℂ) := by exact_mod_cast h
  rw [he, smul_smul, ← sub_nonneg]
  simpa only [sub_smul, one_smul] using ((vecProj_posSemidef v).smul (sub_nonneg.mpr hc)).nonneg

theorem triangle_normalized_direct (X : Matrix F (Fin d) ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) (v : Fin d → F → ℂ) (g : Fin d → ℝ)
    (hL : Lᴴ * L ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p)
    (hv : ∀ i, (X * Lᴴ)ᵀ i = (g i:ℂ) • v i) (hg : ∀ i, 32/33 ≤ g i) :
    (∑ i, (p i:ℂ) • vecProj (v i)) ≤ (2:ℂ) • ∑ i, (p i:ℂ) • vecProj (Xᵀ i) := by
  let c : ℂ := (((33/32:ℝ)^2:ℝ):ℂ)
  let a : ℂ := (((32/31:ℝ)^2:ℝ):ℂ)
  have hc : 0 ≤ c := by unfold c; exact_mod_cast (show 0 ≤ (33/32:ℝ)^2 by positivity)
  have hca : c * a ≤ 2 := by
    unfold c a
    exact_mod_cast (show (33/32:ℝ)^2 * (32/31:ℝ)^2 ≤ 2 by norm_num)
  calc
    _ ≤ c • (∑ i, (p i:ℂ) • vecProj ((X * Lᴴ)ᵀ i)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hv, smul_comm c (p i:ℂ), ← sub_nonneg, ← smul_sub]
      exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
        (triangle_scale (v i) (g i) (hg i)))).smul (by exact_mod_cast hp i)).nonneg
    _ ≤ c • (a • ∑ i, (p i:ℂ) • vecProj (Xᵀ i)) := by
      rw [← sub_nonneg, ← smul_sub]
      exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
        (triangle_weighted_direct X L p hL ht hp hs))).smul hc).nonneg
    _ ≤ _ := by
      rw [smul_smul, ← sub_nonneg, ← sub_smul]
      refine (Matrix.PosSemidef.smul ?_ (sub_nonneg.mpr hca)).nonneg
      exact Matrix.posSemidef_sum _ fun i _ =>
        (vecProj_posSemidef _).smul (by exact_mod_cast hp i)

theorem triangle_normalized (X : Matrix F (Fin d) ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) (v : Fin d → F → ℂ) (g : Fin d → ℝ)
    (hL : L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p)
    (hv : ∀ i, (X * Lᴴ)ᵀ i = (g i:ℂ) • v i) (hg : ∀ i, 32/33 ≤ g i) :
    (∑ i, (p i:ℂ) • vecProj (v i)) ≤ (2:ℂ) • ∑ i, (p i:ℂ) • vecProj (Xᵀ i) :=
  triangle_normalized_direct X L p v g (triangle_gram (by positivity) hL) ht hp hs hv hg

end QuantumCommon
