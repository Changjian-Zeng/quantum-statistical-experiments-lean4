import RayBase

noncomputable section
namespace RayForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 750000

variable {F : Type} [Fintype F] [DecidableEq F]

theorem profile_range (T : Sq F) {w : ℝ} (hw : 1 ≤ w) (h0 : T ≤ 1)
    (h : (1 : Sq F) - T ≤ (1 / (4*w)) • (1 : Sq F)) (z : ℝ)
    (hz : z ∈ Set.Ioo (-1:ℝ) 1) :
    (T + z • (w • (1-T))).PosDef ∧ T + z • (w • (1-T)) ≤ (2:ℝ) • (1 : Sq F) := by
  let K := w • (1-T)
  have wp := zero_lt_one.trans_le hw
  have tn := sub_nonneg.mpr h0
  have kn : 0 ≤ K := smul_nonneg wp.le tn
  have tk : 1 - T ≤ K := by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hw tn
  have ku : K ≤ (1/4 : ℝ) • (1 : Sq F) := by
    have a := smul_le_smul_of_nonneg_left h wp.le
    rwa [smul_smul,show w * (1/(4*w)) = 1/4 by field_simp] at a
  have bound (y : ℝ) (hy : y ≤ 1) : y • K ≤ (1/4 : ℝ) • (1 : Sq F) := by
    refine le_trans ?_ ku
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hy kn
  constructor
  · have lower : (1/2 : ℝ) • (1 : Sq F) ≤ T + z • K := by
      have e := add_le_add (tk.trans ku) (bound (-z) (by linarith [hz.1]))
      rw [neg_smul,← sub_eq_add_neg,sub_sub,← add_smul] at e
      rw [show (1/2:ℝ) = 1-(1/4+1/4) by norm_num,sub_smul,one_smul]
      exact sub_le_comm.mp e
    have a := (PosDef.one.smul (show (0:ℝ) < 1/2 by norm_num)).add_posSemidef
      (Matrix.le_iff.mp lower)
    rwa [add_sub_cancel] at a
  · refine (add_le_add h0 (bound z hz.2.le)).trans ?_
    have e : (1/4 : ℝ) • (1 : Sq F) ≤ 1 := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (show (1/4 : ℝ) ≤ 1 by norm_num) (show (0 : Sq F) ≤ 1 from zero_le_one)
    rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
    exact add_le_add le_rfl e

end RayForms
#print axioms RayForms.profile_range