import QuantumCommon.ArcTaylorGeneralSeries

/-! A fixed unitary spectral frame intertwines the scalar series and
matrix powers. No eigenbasis is varied continuously. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Filter FormalMultilinearSeries
open scoped Topology ComplexOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {A : Sq I}

def arcTaylor_frame (U : unitary (Sq I)) : (I → ℝ) →L[ℝ] Sq I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => (U : Sq I) * realDiag d * (U : Sq I)ᴴ
      map_add' := by
        intro d e
        have h : realDiag (d + e) = realDiag d + realDiag e := by
          simp [realDiag,← diagonal_add]
        rw [h,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro c d
        have h : realDiag (c • d) = c • realDiag d := by
          simp [realDiag,← diagonal_smul,Complex.real_smul]
        simp only [h,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }

theorem arcTaylor_frame_one (U : unitary (Sq I)) : arcTaylor_frame U 1 = 1 := by
  change (U : Sq I) * realDiag (1 : I → ℝ) * (U : Sq I)ᴴ = 1
  simp only [realDiag,Pi.one_apply,Complex.ofReal_one,diagonal_one,Matrix.mul_one]
  exact Unitary.coe_mul_star_self U

theorem arcTaylor_frame_pow (U : unitary (Sq I)) (d : I → ℝ) (n : ℕ) :
    arcTaylor_frame U (d ^ n) = arcTaylor_frame U d ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,arcTaylor_frame_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    have h : (U : Sq I)ᴴ * (U : Sq I) = 1 := Unitary.coe_star_mul_self U
    let V : Sq I := U
    change V * realDiag (d^n * d) * Vᴴ =
      (V * realDiag (d^n) * Vᴴ) * (V * realDiag d * Vᴴ)
    rw [Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ,
      ← Matrix.mul_assoc Vᴴ, h, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc V (realDiag (d^n)) (realDiag d), realDiag_mul]
    rfl

theorem arcTaylor_frame_norm (U : unitary (Sq I)) (d : I → ℝ) :
    ‖arcTaylor_frame U d‖ = ‖d‖ := by
  change ‖(U : Sq I) * realDiag d * ((star U : unitary (Sq I)) : Sq I)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,realDiag,
    Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (Complex.norm_real (d i)).le.trans (norm_le_pi_norm d i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (Complex.norm_real (d i)).ge.trans (norm_le_pi_norm (fun i => (d i : ℂ)) i)

theorem arcTaylor_shrink (ha : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ‖(1 : Sq I) - (c : ℂ) • A‖ < 1 := by
  let U := ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  let c := (‖d‖ + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : A = arcTaylor_frame U d := spec_eq ha.1
  have hs : (c : ℂ) • A = c • A := by
    ext i j : 1
    simp [Complex.real_smul]
  refine ⟨c,hc,?_⟩
  rw [hs,he,← map_smul,← arcTaylor_frame_one U,← map_sub,
    arcTaylor_frame_norm,pi_norm_lt_iff one_pos]
  intro i
  have h0 : 0 < d i := ha.eigenvalues_pos i
  have h1 : c*d i < 1 := by
    rw [show c = (‖d‖ + 1)⁻¹ from rfl,inv_mul_lt_iff₀ (by positivity),mul_one]
    exact (le_trans (le_abs_self _) (norm_le_pi_norm d i)).trans_lt
      (lt_add_one _)
  simp only [Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr h1.le)]
  exact sub_lt_self _ (mul_pos hc h0)

theorem arcTaylor_matrix_log (ha : A.PosDef) (hc : ‖(1 : Sq I) - A‖ < 1) :
    ofScalarsSum arcTaylor_weights (1 - A) = mlog A := by
  let U := ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  have he : A = arcTaylor_frame U d := spec_eq ha.1
  have ht : 1 - A = arcTaylor_frame U (1 - d) := by
    rw [map_sub, arcTaylor_frame_one,he]
  rw [ht,arcTaylor_frame_norm,pi_norm_lt_iff one_pos] at hc
  have hh : HasSum (fun n : ℕ => arcTaylor_weights n • (1 - d)^n)
      (fun i => Real.log (d i)) := by
    apply Pi.hasSum.mpr
    intro i
    have h : |(1-d) i| < 1 := hc i
    simpa [Pi.pow_apply] using arcTaylor_scalar h
  rw [ofScalars_sum_eq,ht]
  have hs := (arcTaylor_frame U).hasSum hh
  simp only [map_smul,arcTaylor_frame_pow] at hs
  rw [hs.tsum_eq]
  exact (mlog_eq ha.1).symm

theorem arcTaylor_exp_frame (U : unitary (Sq I)) (d : I → ℝ) :
    NormedSpace.exp (arcTaylor_frame U d) = arcTaylor_frame U (fun i => Real.exp (d i)) := by
  have hh : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • d^n) (fun i => Real.exp (d i)) := by
    apply Pi.hasSum.mpr
    intro i
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (d i)
  have hs := (arcTaylor_frame U).hasSum hh
  simp only [map_smul,arcTaylor_frame_pow] at hs
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _).unique hs

theorem arcTaylor_exp_log (ha : A.PosDef) (t : ℝ) :
    NormedSpace.exp (t • mlog A) = mpow A t := by
  let U := ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  have he : mlog A = arcTaylor_frame U (fun i => Real.log (d i)) := mlog_eq ha.1
  rw [he,← map_smul,arcTaylor_exp_frame]
  have hp (i : I) : Real.exp ((t • fun j => Real.log (d j)) i) = d i ^ t := by
    rw [Real.rpow_def_of_pos (ha.eigenvalues_pos i),Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [hp]
  exact (mpow_eq ha.1 t).symm

end QuantumCommon
