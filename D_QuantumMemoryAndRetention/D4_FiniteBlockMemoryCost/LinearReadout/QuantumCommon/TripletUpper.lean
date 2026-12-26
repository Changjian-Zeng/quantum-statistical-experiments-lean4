import QuantumCommon.TriData

/-! The three classical coordinates each see only two system vectors.
Split each coordinate into their plane and its normal line. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

private def triNormal (j t : Fin 3) : ℂ := if j = t then 1 else -1

private def triLine (j : Fin 3) := (3 : ℂ)⁻¹ • vecProj (triNormal j)

private theorem triLine_rank (j : Fin 3) : (triLine j).rank ≤ 1 := by
  have he : triLine j = vecMulVec ((3 : ℂ)⁻¹ • triNormal j) (star (triNormal j)) := by
    ext a b
    simp only [triLine, Matrix.smul_apply, vecProj_apply, vecMulVec_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, mul_assoc]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

private theorem triPlane_rank (j : Fin 3) : (1 - triLine j).rank ≤ 2 := by
  let M := 1 - triLine j
  have hw : triNormal j ≠ 0 := fun h => by
    have hj := congrFun h j
    simp [triNormal] at hj
  have hf : triLine j *ᵥ triNormal j = triNormal j := by
    funext i
    fin_cases j <;> fin_cases i <;>
      norm_num [triLine, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecProj_apply, triNormal]
  have hn : triNormal j ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    unfold M
    rw [sub_mulVec, one_mulVec, hf, sub_self]
  have hd : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero.mp h] at hn
    exact hw hn
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  change M.rank + _ = 3 at h
  change M.rank ≤ 2
  omega

private theorem triLine_commute (i j : Fin 3) (h : i ≠ j) :
    triLine j * triX i = triX i * triLine j := by
  have hz : star (triNormal j) ⬝ᵥ triVec i = 0 := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | norm_num [dotProduct, Fin.sum_univ_three, triNormal, triVec]
  have hp : vecProj (triNormal j) * vecProj (triVec i) = 0 := by
    rw [vecProj, vecProj, vecMulVec_mul_vecMulVec, vecMulVec_smul, hz, zero_smul]
  have hp' : vecProj (triVec i) * vecProj (triNormal j) = 0 := by
    simpa only [conjTranspose_mul, (vecProj_isHermitian _).eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hp
  unfold triX triLine
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hp, hp']

private def triAxis (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun i => if i = j then (1 : ℂ) else 0)

private theorem triAxis_rank (j : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (M ⊗ₖ triAxis j).rank ≤ M.rank := by
  let V : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
    Matrix.of fun z i => if z.2 = j then (if z.1 = i then 1 else 0) else 0
  have he : M ⊗ₖ triAxis j = V * M * Vᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases hb : b = j <;> by_cases hd : d = j <;>
      simp [Matrix.mul_apply, V, triAxis, diagonal_apply, hb, hd]
    grind
  rw [he]
  exact memory_factor_rank _ _ _

private def triPiece (j : Fin 3) (t : Bool) :=
  if t then triLine j else 1 - triLine j

private theorem triPiece_commute (i j : Fin 3) (t : Bool) :
    (triPiece j t ⊗ₖ triAxis j) * (triX i ⊗ₖ triD i) =
    (triX i ⊗ₖ triD i) * (triPiece j t ⊗ₖ triAxis j) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  have he : triAxis j * triD i = triD i * triAxis j := by
    unfold triAxis triD
    rw [Matrix.mul_smul, Matrix.smul_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  by_cases h : i = j
  · subst i
    have hz : triAxis j * triD j = 0 := by
      unfold triAxis triD
      rw [Matrix.mul_smul, diagonal_mul_diagonal]
      ext a b
      by_cases h : a = j <;> simp [diagonal_apply, h, triVec]
    rw [← he, hz]
    ext x y
    simp
  · have hc : triPiece j t * triX i = triX i * triPiece j t := by
      cases t <;> simp [triPiece, Matrix.sub_mul, Matrix.mul_sub, triLine_commute i j h]
    rw [hc, he]

theorem triplet_upper :
    ViaMemory 2 (fun i => triX i ⊗ₖ triD i) (fun i => triX i ⊗ₖ triD i) := by
  let K := fun z : Fin 3 × Bool => triPiece z.1 z.2 ⊗ₖ triAxis z.1
  apply (memory_rank_iff _ _ _).mpr
  apply rankExact_normalize _ K
  · intro x hx
    by_contra! hz
    apply hx
    funext z
    have he : K (z.2, false) + K (z.2, true) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ triAxis z.2 := by
      ext i j
      simp only [K, triPiece, Bool.false_eq_true, ite_false, ite_true, Matrix.add_apply,
        kroneckerMap_apply, Matrix.sub_apply]
      ring
    have hh : ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ triAxis z.2) *ᵥ x = 0 := by
      rw [← he, add_mulVec, hz, hz, add_zero]
    have hv := congrFun hh z
    rw [top_right_slice] at hv
    simpa [triAxis, mulVec_diagonal] using hv
  · rintro ⟨j, t⟩
    refine (triAxis_rank j (triPiece j t)).trans ?_
    cases t
    · exact triPlane_rank j
    · exact (triLine_rank j).trans (by decide)
  · intro i
    have hx : (triX i).IsHermitian := by
      simp [IsHermitian, triX, (vecProj_isHermitian _).eq]
    have hd : (triD i).IsHermitian := by
      rw [IsHermitian, triD, conjTranspose_smul]
      simp [triVec]
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hx.eq, hd.eq]
  · exact fun z i => triPiece_commute i z.1 z.2

end QuantumCommon
