import QuantumSpectral.MeetCap
import QuantumSpectral.MeetPin
import QuantumSpectral.MeetDet

namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

theorem short_slice_all {X : Space 4} (r : ℝ) (jx : shortJ * X = X)
    (hx : X ∈ hull (singleSet (Real.exp r • shortP)) ∪ hull (singleSet (Real.exp r • shortQ))) :
    ∃ h ∈ Icc (0:ℝ) 1, ∀ i j, ‖meetMinor X i j‖ ≤ shortCap r h := by
  have pm := posSemidef_self_mul_conjTranspose X
  have jg : shortJ * (X*Xᴴ) = X*Xᴴ := by rw [← Matrix.mul_assoc,jx]
  have a : 0 ≤ ((X*Xᴴ) 0 0).re := (Complex.le_def.mp (pm.diag_nonneg (i:=0))).1
  have b : 0 ≤ ((X*Xᴴ) 1 1).re := (Complex.le_def.mp (pm.diag_nonneg (i:=1))).1
  obtain ⟨h,hh,le⟩ : ∃ h ∈ Icc (0:ℝ) 1,
      ((X*Xᴴ) 0 0).re * ((X*Xᴴ) 1 1).re ≤ (shortCap r h)^2 := by
    rcases hx with l|l
    · have m := (single_gram_iff (shortP_flat.1.smul (Real.exp_pos r).le) X).mp l
      exact short_cap_left a b r (meet_pin_left pm jg r m)
    · have m := (single_gram_iff (shortQ_flat.1.smul (Real.exp_pos r).le) X).mp l
      obtain ⟨h,hh,t⟩ := short_cap_right b a r (meet_pin_right pm jg r m)
      exact ⟨h,hh,by rw [mul_comm]; exact t⟩
  exact ⟨h,hh,fun i j => (sq_le_sq₀ (norm_nonneg _) (short_cap_pos r h).le).mp
    ((meet_minor_norm X i j).trans le)⟩

theorem short_slice {X : Space 4} (r : ℝ) (jx : shortJ * X = X)
    (hx : X ∈ hull (singleSet (Real.exp r • shortP)) ∪ hull (singleSet (Real.exp r • shortQ))) :
    ∃ h ∈ Icc (0:ℝ) 1, ‖meetMinor X 0 1‖ ≤ shortCap r h := by
  obtain ⟨h,hh,u⟩ := short_slice_all r jx hx
  exact ⟨h,hh,u 0 1⟩

theorem short_cap_continuous (r : ℝ) : Continuous (shortCap r) := by
  have u : Continuous shortU := by
    unfold shortU
    fun_prop (disch := norm_num)
  have v : Continuous shortV := by
    unfold shortV
    fun_prop (disch := norm_num)
  have t : Continuous shortX :=
    v.div (continuous_const.mul u) (fun h => (mul_pos (by norm_num) (shortU_pos h)).ne')
  unfold shortCap
  fun_prop

theorem short_max (r : ℝ) : ∃ h ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    shortCap r t ≤ shortCap r h := by
  obtain ⟨h,hh,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (short_cap_continuous r).continuousOn
  exact ⟨h,hh,fun _ ht => u ht⟩

end QuantumSpectral

#print axioms QuantumSpectral.short_slice_all
#print axioms QuantumSpectral.short_slice
#print axioms QuantumSpectral.short_cap_continuous
#print axioms QuantumSpectral.short_max
