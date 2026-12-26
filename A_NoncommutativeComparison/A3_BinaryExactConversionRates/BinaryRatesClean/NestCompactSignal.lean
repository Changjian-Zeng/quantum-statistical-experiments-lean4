import QuantumCommon.MeanDualMetric

noncomputable section
namespace NestCompact
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
set_option maxHeartbeats 430000
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B H K : Sq I} {a d : ℝ}

omit [DecidableEq I] in
theorem normalized_difference (hb : IsQuantumState B) (ha : IsQuantumState A)
    (lt : a < 1) (le : a • A ≤ B) :
    IsQuantumState ((1-a)⁻¹ • (B - a • A)) := by
  refine ⟨(Matrix.le_iff.mp le).smul (inv_pos.mpr (sub_pos.mpr lt)).le,?_⟩
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,hb.2,ha.2,
    show (1:ℂ) - a • (1:ℂ) = (1-a) • (1:ℂ) by rw [sub_smul,one_smul],
    inv_smul_smul₀ (sub_pos.mpr lt).ne']

theorem signal_states (hb : IsQuantumState B) (ha : IsQuantumState A)
    (pb : B.PosDef) (pa : A.PosDef) :
    ∃ H K : Sq I, IsQuantumState H ∧ IsQuantumState K ∧
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
        (1-a) • ((1-a) • H + a • K) + a • A = B ∧
        (1-a) • (a • H + (1-a) • K) + a • A = A := by
  obtain ⟨x,xp,hx⟩ := mean_psd_scale pb ha.1
  obtain ⟨y,yp,hy⟩ := mean_psd_scale pa hb.1
  rw [Complex.coe_smul,← Matrix.le_iff] at hx hy
  obtain ⟨a,p,t⟩ := exists_between (lt_min (lt_min (half_pos xp) (half_pos yp))
    (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨h,u⟩ := lt_min_iff.mp t
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  have b : (2*a) • A ≤ B :=
    (smul_le_smul_of_nonneg_right (show 2*a ≤ x by linarith) ha.1.nonneg).trans hx
  have c : (2*a) • B ≤ A :=
    (smul_le_smul_of_nonneg_right (show 2*a ≤ y by linarith) hb.1.nonneg).trans hy
  let H := (1-2*a)⁻¹ • (B - (2*a) • A)
  have s : IsQuantumState H := normalized_difference hb ha (by linarith) b
  have e : (1-2*a) • H = B - (2*a) • A :=
    smul_inv_smul₀ (by linarith : 1-2*a ≠ 0) _
  have le : a • H ≤ A := by
    have low := smul_le_smul_of_nonneg_right (show (1:ℝ) ≤ 2 * (1-2*a) by linarith) s.1.nonneg
    rw [one_smul,mul_smul,e] at low
    have g := low.trans (smul_le_smul_of_nonneg_left
      (sub_le_self B ((ha.1.smul (show 0 ≤ 2*a by positivity)).nonneg)) (show (0:ℝ) ≤ 2 by norm_num))
    have k := smul_le_smul_of_nonneg_left g p.le
    rw [smul_smul a (2:ℝ) B,mul_comm a (2:ℝ)] at k
    exact k.trans c
  let K := (1-a)⁻¹ • (A - a • H)
  have j : IsQuantumState K := normalized_difference ha s (by linarith) le
  have f : (1-a) • K = A - a • H := smul_inv_smul₀ (by linarith : 1-a ≠ 0) _
  refine ⟨H,K,s,j,a,p,by linarith,?_,?_⟩
  · rw [smul_add,smul_comm (1-a) a K,f]
    calc
      _ = (1-2*a) • H + (2*a) • A := by module
      _ = _ := by rw [e,sub_add_cancel]
  · rw [f,add_sub_cancel]
    module

end NestCompact
#print axioms NestCompact.normalized_difference
#print axioms NestCompact.signal_states