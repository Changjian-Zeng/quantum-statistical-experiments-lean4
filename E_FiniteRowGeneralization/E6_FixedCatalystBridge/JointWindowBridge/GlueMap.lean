import ShiftDisk

noncomputable section
namespace LieMemory
open Matrix Metric
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

def glueMap (R S T : LineData d) (c : ℝ) (w : ℂ) :=
  diskMatrix R.backward w * diskMatrix S.forward w *
    diskMatrix T.forward (shiftDisk c w) * (diskMatrix T.forward (shiftDisk c 0))ᴴ

theorem shifted_unitary (T : LineData d) (c : ℝ) :
    diskMatrix T.forward (shiftDisk c 0) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have e : shiftDisk c 0 = stripCoordinate (Complex.I * (-c : ℝ)) := by
    simp [shiftDisk]
  rw [e]
  exact T.pair.axial (-c)

theorem glueMap_zero (R S T : LineData d) (c : ℝ) :
    glueMap R S T c 0 = 1 := by
  have hr := R.pair.origin.2
  have hs := S.pair.origin.1
  rw [stripMatrix,stripCoordinate_zero] at hr hs
  rw [glueMap,hr,hs,Matrix.one_mul,Matrix.one_mul]
  exact mem_unitaryGroup_iff.mp (shifted_unitary T c)

theorem glueMap_analytic (R S T : LineData d) (c : ℝ) :
    AnalyticOnNhd ℂ (glueMap R S T c) (ball 0 1) := by
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  have h : AnalyticAt ℂ (fun w => diskMatrix T.forward (shiftDisk c w)) z :=
    (T.pair.disk.forward _ (mem_ball_zero_iff.mpr (shiftDisk_norm c hz'))).comp
      (shiftDisk_analytic c hz'.le)
  exact (((R.pair.disk.backward z hz).mul (S.pair.disk.forward z hz)).mul h).mul
    (analyticAt_const (v := (diskMatrix T.forward (shiftDisk c 0))ᴴ))

theorem disk_entry_norm_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Space d, (∀ i j, ‖M i j‖ ≤ A) → ‖M‖ ≤ C := by
  let L : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  refine ⟨‖L‖ * A,mul_nonneg (norm_nonneg _) hA,fun M h => ?_⟩
  have q : ‖fun i j => M i j‖ ≤ A :=
    (pi_norm_le_iff_of_nonneg hA).mpr fun i => (pi_norm_le_iff_of_nonneg hA).mpr (h i)
  exact (L.le_opNorm (fun i j => M i j)).trans
    (mul_le_mul_of_nonneg_left q (norm_nonneg _))

theorem glueMap_bounded (R S T : LineData d) (c : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖glueMap R S T c z‖ ≤ C := by
  obtain ⟨A,hA,a⟩ := disk_entry_norm_bound (d := d)
    (Real.sqrt_nonneg (min 1 (min R.a R.b⁻¹))⁻¹)
  obtain ⟨B,_,b⟩ := disk_entry_norm_bound (d := d)
    (Real.sqrt_nonneg |max 1 (max S.b S.a⁻¹)|)
  obtain ⟨C,_,j⟩ := disk_entry_norm_bound (d := d)
    (Real.sqrt_nonneg |max 1 (max T.b T.a⁻¹)|)
  refine ⟨A * B * C * ‖(diskMatrix T.forward (shiftDisk c 0))ᴴ‖,fun z hz => ?_⟩
  have p := a _ (R.pair.disk.inverseBound z hz)
  have q := b _ (S.pair.disk.bounded z hz)
  have r := j _ (T.pair.disk.bounded _ (shiftDisk_norm c hz))
  have t := (norm_mul_le _ _).trans (mul_le_mul p q (norm_nonneg _) hA)
  have u := (norm_mul_le _ _).trans
    (mul_le_mul t r (norm_nonneg _) ((norm_nonneg _).trans t))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))

end LieMemory
