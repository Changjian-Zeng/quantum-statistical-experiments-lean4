import QuantumCommon.FcFace

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [Fintype G] {X : Fin 2 → Sq I}
  {Y : Fin 2 → Sq G} {p q d c : ℝ}

/-- The identity at zero uses the continuous logarithmic extension. -/
theorem fcFace_curve (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1) (hd : 0 < d) (s : ℝ) :
    altCurve (fcFace u hp ht) d s = altCurve u (d / p) s := by
  have h (r : ℝ) (hr : r ≠ 0) : altCurve (fcFace u hp ht) d r = altCurve u (d / p) r := by
    rw [altCurve_eq _ hd hr,altCurve_eq _ (div_pos hd hp) hr,fcFace_power]
    erw [smul_smul,Real.div_rpow hd.le hp.le,Real.rpow_neg hp.le,div_eq_mul_inv,
      mul_assoc]
    rfl
  by_cases hs : s = 0
  · subst s
    let E := {r : ℝ | altCurve (fcFace u hp ht) d r = altCurve u (d / p) r}
    have hh : IsClosed E := isClosed_eq (altCurve_continuous _ hd)
      (altCurve_continuous _ (div_pos hd hp))
    have hi : Set.Ioc (0:ℝ) 1 ⊆ E := fun r hr => h r hr.1.ne'
    have he := hh.closure_subset_iff.mpr hi
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at he
    exact he (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  · exact h s hs

theorem fcFace_slope (hp : 0 < p) (hd : 0 < d) (s : ℝ) :
    winSlope (d / p) s = winSlope p⁻¹ s + p ^ (-s) * winSlope d s := by
  by_cases hs : s = 0
  · simp [winSlope, hs,Real.log_div hd.ne' hp.ne',Real.log_inv]
    ring
  rw [winSlope, winSlope, winSlope, ite_eq_right hs,ite_eq_right hs,ite_eq_right hs,
    Real.div_rpow hd.le hp.le,Real.rpow_neg hp.le,Real.inv_rpow hp.le]
  ring

theorem fcFace_curve_scale (u : WinFace X) (hp : 0 < p) (hd : 0 < d) (s : ℝ) :
    altCurve u (d / p) s =
      winSlope p⁻¹ s • (1 : Sq u.W) + p ^ (-s) • altCurve u d s := by
  have h (i : u.H) :
      winSlope (d / p * (u.weakPos.1.eigenvalues i)⁻¹) s =
        winSlope p⁻¹ s + p ^ (-s) * winSlope (d * (u.weakPos.1.eigenvalues i)⁻¹) s := by
    rw [div_mul_eq_mul_div]
    exact fcFace_slope hp (mul_pos hd (inv_pos.mpr (u.weakPos.eigenvalues_pos i))) s
  unfold altCurve
  simp_rw [h]
  rw [binEval_affine,winGram u.weakPos u.hj]

variable [DecidableEq I] [DecidableEq G]

theorem fcFace_domain (u : WinFace X) (v : WinFace Y) (hp : 0 < p) (ht : p ≤ 1) :
    altDomain (fcFace u hp ht) v = altDomain u v := by
  ext C
  erw [altDomain_iff _ _ _ 1,altDomain_iff u v _ 1]
  simp [WinSDP,fcFace_core]
  rfl

theorem fcFace_path (u : WinFace X) (v : WinFace Y) (hp : 0 < p) (ht : p ≤ 1)
    (hc : 0 < c) {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) (s : ℝ) :
    altPath (fcFace u hp ht) v c s C = p ^ (-s) • altPath u v (c / p) s C := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  have e (A : Sq v.W) (a b : ℝ) :
      meanDualApply Ψ (a • (1 : Sq v.W) + b • A) =
        a • (1 : Sq u.W) + b • meanDualApply Ψ A := by
    simp only [meanDualApply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Finset.sum_add_distrib,← Finset.smul_sum,Ψ.trace_preserving]
  have he : altCurve v c⁻¹ s = winSlope p⁻¹ s • (1 : Sq v.W) +
      p ^ (-s) • altCurve v (c / p)⁻¹ s := by
    rw [← fcFace_curve_scale v hp (inv_pos.mpr (div_pos hc hp)),inv_div,
      div_right_comm, div_self hp.ne',one_div]
  unfold altPath
  erw [fcFace_curve u hp ht one_pos,fcFace_curve_scale u hp one_pos,he,
    winDual_eq,winDual_eq,e,add_sub_add_left_eq_sub,smul_sub]
  rfl

theorem fcFace_target_domain (u : WinFace X) (v : WinFace Y) (hq : 0 < q) (hs : q ≤ 1) :
    altDomain u (fcFace v hq hs) = altDomain u v := by
  ext C
  erw [altDomain_iff _ _ _ 1,altDomain_iff u v _ 1]
  simp [WinSDP,fcFace_core]
  rfl

omit [DecidableEq I] [DecidableEq G] in
theorem fcFace_target_path (u : WinFace X) (v : WinFace Y)
    (hq : 0 < q) (hs : q ≤ 1) (hc : 0 < c) (C : Sq (u.W × v.W)) (s : ℝ) :
    altPath u (fcFace v hq hs) c s C = altPath u v (c * q) s C := by
  unfold altPath
  erw [fcFace_curve v hq hs (inv_pos.mpr hc),mul_inv,div_eq_mul_inv]
  rfl

/-- For any pair of retentions the same matrix is feasible along the
    shifted path, with a positive factor at each real parameter. -/
theorem fcFace_path_two (u : WinFace X) (v : WinFace Y)
    (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1)
    (hc : 0 < c) {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) (s : ℝ) :
    altPath (fcFace u hp ht) (fcFace v hq hs) c s C =
      p ^ (-s) • altPath u v (c * q / p) s C := by
  erw [fcFace_target_path _ _ hq hs hc,fcFace_path u v hp ht (mul_pos hc hq) hC]

end QuantumCommon
