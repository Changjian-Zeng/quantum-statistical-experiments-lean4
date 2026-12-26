import QuantumCommon.AltQuadRat

/-! A feasible identity channel whose signed test is invisible on real vectors. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 240000

def altPhaseRoot (b : Bool) : Sq (Fin 2) :=
  (3/5 : ℝ) • (1 : Sq (Fin 2)) +
    (1/10 : ℝ) • vecProj ![(1:ℂ), if b then Complex.I else -Complex.I]

theorem altPhaseRoot_pos (b : Bool) : (altPhaseRoot b).PosDef :=
  (PosDef.one.smul (by norm_num : (0:ℝ) < 3/5)).add_posSemidef
    ((vecProj_posSemidef _).smul (by norm_num : (0:ℝ) ≤ 1/10))

def altPhasePair (b : Bool) : Fin 2 → Sq (Fin 2) :=
  ![mpow (altPhaseRoot b) 2, (1/2 : ℝ) • (1 : Sq (Fin 2))]

theorem altPhasePair_pos (b : Bool) (i : Fin 2) : (altPhasePair b i).PosDef := by
  fin_cases i
  · exact mpow_posDef (altPhaseRoot_pos b) 2
  · exact PosDef.one.smul (by norm_num : (0:ℝ) < 1/2)

theorem altPhasePair_state (b : Bool) (i : Fin 2) : IsQuantumState (altPhasePair b i) := by
  refine ⟨(altPhasePair_pos b i).posSemidef,?_⟩
  fin_cases i
  · change (mpow (altPhaseRoot b) 2).trace = 1
    rw [show (2:ℝ) = 1+1 by norm_num, mpow_add (altPhaseRoot_pos b), mpow_one (altPhaseRoot_pos b)]
    cases b <;> apply Complex.ext <;>
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, altPhaseRoot,
        Matrix.one_apply, vecProj_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.smul_re, Complex.smul_im]
  · change ((1/2 : ℝ) • (1 : Sq (Fin 2))).trace = 1
    norm_num [Matrix.trace, Fin.sum_univ_two, Complex.real_smul]

def altPhaseFace (b : Bool) : WinFace (altPhasePair b) where
  H := Fin 2
  W := Fin 2
  U := 1
  J := 1
  hu := by simp
  hj := by simp
  fixed := by simp
  anchor := by simp
  weakPos := by simpa using altPhasePair_pos b 0
  corePos := by simpa using altPhasePair_pos b 1

def altPhaseChoi : Sq ((altPhaseFace false).W × (altPhaseFace true).W) :=
  choiOnPairs (CPTPMap.id (Fin 2)).toLinearMap

theorem altPhaseChoi_mem : altPhaseChoi ∈ altDomain (altPhaseFace false) (altPhaseFace true) := by
  refine winSDP_iff.mpr ⟨CPTPMap.id (Fin 2),rfl,?_,by simp⟩
  let K (b : Bool) : Sq (Fin 2) := (altPhaseFace b).core
  change (CPTPMap.id (Fin 2)).apply (K false) = K true
  rw [CPTPMap.id_apply]
  have h (b : Bool) : K b = (1/2:ℝ) • (1 : Sq (Fin 2)) := by
    let U := (1 : Sq (Fin 2))
    change Uᴴ * (Uᴴ * (altPhasePair b 1) * U) * U = _
    simp [U,altPhasePair]
  exact (h false).trans (h true).symm

theorem altPhase_matrix_eq (q : ℚ) :
    altMatrix (altPhaseFace false) (altPhaseFace true) 1 q altPhaseChoi =
      (q:ℝ)⁻¹ • (mpow (altPhasePair false 0) (-(q:ℝ)) - mpow (altPhasePair true 0) (-(q:ℝ))) := by
  let U := (1 : Sq (Fin 2)) * 1
  let T := CPTPMap.id (Fin 2)
  let A := mpow (altPhasePair false 0) (-(q:ℝ))
  let B := mpow (altPhasePair true 0) (-(q:ℝ))
  change (q:ℝ)⁻¹ • (Uᴴ * A * U - ((1:ℝ)^(-(q:ℝ))) •
    winDual (choiOnPairs T.toLinearMap) (Uᴴ * B * U)) = (q:ℝ)⁻¹ • (A - B)
  have hd : meanDualApply T B = B := by
    change (∑ _ : Fin 1, (1 : Sq (Fin 2))ᴴ * B * 1) = B
    simp
  rw [winDual_eq]
  simp only [U, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, hd, Real.one_rpow, one_smul]

theorem altPhase_matrix :
    altMatrix (altPhaseFace false) (altPhaseFace true) 1 (-1/2) altPhaseChoi =
      (-2:ℝ) • (altPhaseRoot false - altPhaseRoot true) := by
  have hp (b : Bool) : mpow (altPhasePair b 0) (1/2) = altPhaseRoot b := by
    change mpow (mpow (altPhaseRoot b) 2) (1/2) = _
    rw [mpow_mpow (altPhaseRoot_pos b), show (2:ℝ)*(1/2) = 1 by norm_num,
      mpow_one (altPhaseRoot_pos b)]
  rw [altPhase_matrix_eq]
  rw [show ((-1/2:ℚ):ℝ)⁻¹ = -2 by norm_num, show -((-1/2:ℚ):ℝ) = 1/2 by norm_num, hp, hp]

theorem altPhase_half_mem : (-1/2 : ℚ) ∈ winNetNat 2 := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨1, by simp, by norm_num⟩

theorem altPhase_pair_transpose : altPhasePair true 0 = (altPhasePair false 0)ᵀ := by
  have h : altPhaseRoot true = (altPhaseRoot false)ᵀ := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [altPhaseRoot, Matrix.one_apply, vecProj_apply, Complex.star_def]
  change mpow (altPhaseRoot true) 2 = (mpow (altPhaseRoot false) 2)ᵀ
  rw [h, mpow_transpose (altPhaseRoot_pos false)]

theorem altPhase_real (q : ℚ) (x : Fin 2 → ℝ) :
    altQuad (altPhaseFace false) (altPhaseFace true) 1 q (fun i => (x i : ℂ))
      altPhaseChoi = 0 := by
  let z : Fin 2 → ℂ := fun i => (x i : ℂ)
  have hz : star z = z := by ext i; simp [z]
  let M : Sq (Fin 2) := altMatrix (altPhaseFace false) (altPhaseFace true) 1 q altPhaseChoi
  change (star z ⬝ᵥ (M *ᵥ z)).re = 0
  have hm : M = (q:ℝ)⁻¹ • (mpow (altPhasePair false 0) (-(q:ℝ)) -
      (mpow (altPhasePair false 0) (-(q:ℝ)))ᵀ) := by
    have e := altPhase_matrix_eq q
    rw [altPhase_pair_transpose, mpow_transpose (altPhasePair_pos false 0)] at e
    exact e
  rw [hz, hm, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
    dotProduct_transpose_mulVec, sub_self, smul_zero, Complex.zero_re]

theorem altPhase_negative :
    altQuad (altPhaseFace false) (altPhaseFace true) 1 (-1/2) ![(1:ℂ),-Complex.I]
      altPhaseChoi = -4/5 := by
  let z : Fin 2 → ℂ := ![(1:ℂ),-Complex.I]
  let M : Sq (Fin 2) := altMatrix (altPhaseFace false) (altPhaseFace true) 1 (-1/2) altPhaseChoi
  change (star z ⬝ᵥ (M *ᵥ z)).re = -4/5
  have hm : M = (-2:ℝ) • (altPhaseRoot false - altPhaseRoot true) := altPhase_matrix
  rw [hm]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply]
  norm_num [z, altPhaseRoot, Matrix.one_apply, vecProj_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.smul_re, Complex.smul_im]

theorem altPhase_grid_failure :
    ¬ WinSDP (altPhaseFace false) (altPhaseFace true) 1 (winNetNat 2) altPhaseChoi := by
  intro h
  have hn := (altMatrix_psd_iff (altPhasePair_state false 0).1 (altPhasePair_state true 0).1
    (show WinSDP (altPhaseFace false) (altPhaseFace true) 1 ∅ altPhaseChoi from altPhaseChoi_mem)
    (-1/2)).mp (h.2.2.2 _ altPhase_half_mem) ![(1:ℂ),-Complex.I]
  rw [altPhase_negative] at hn
  norm_num at hn

end QuantumCommon
