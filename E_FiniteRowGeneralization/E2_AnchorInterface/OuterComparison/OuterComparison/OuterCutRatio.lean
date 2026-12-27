import RowSupport.AnchoredRows
import TraceChannel
import QuantumCommon.OrderDomain

/-! Equality up to a nonnegative factor passes from one pair of exterior
rows to the corresponding pair of outputs. No rank or mass division
is needed when the first row has zero exterior mass. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

theorem outer_cut_ratio {I J τ : Type} {C : τ → Sq I} {B : τ → Sq J}
    (hb : ∀ i, (B i).PosSemidef)
    (ho : ∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef →
      (c • B j - B i).PosSemidef)
    {i j : τ} {p : ℝ} (hp : 0 ≤ p) (he : C i = p • C j) : B i = p • B j := by
  have up := ho i j p hp (by rw [he,sub_self]; exact PosSemidef.zero)
  apply le_antisymm (sub_nonneg.mp up.nonneg)
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_smul]
    exact (hb i).nonneg
  have low := (ho j i p⁻¹ (inv_pos.mpr h).le (by
    rw [he,smul_smul,inv_mul_cancel₀ h.ne',one_smul,sub_self]
    exact PosSemidef.zero)).smul hp
  rw [smul_sub,smul_smul,mul_inv_cancel₀ h.ne',one_smul] at low
  exact sub_nonneg.mp low.nonneg

theorem outer_cut_ratio_error {J : Type} [Fintype J] [DecidableEq J]
    {Q E Y W Z V : Sq J} {p : ℝ} (hy : IsQuantumState Y) (hw : IsQuantumState W)
    (hz : IsQuantumState Z) (hv : IsQuantumState V)
    (ht : BinaryEffect E) (hs : Q * E * Q = E)
    (hp : 0 ≤ p) (he : Q * Z * Q = p • (Q * V * Q)) :
    |(Y * E).trace.re - p * (W * E).trace.re| ≤
      traceDist Z Y hz.1.1 hy.1.1 + p * traceDist V W hv.1.1 hw.1.1 := by
  have cut (M : Sq J) : (Q * M * Q * E).trace = (M * E).trace := by
    rw [Matrix.mul_assoc (Q * M) Q E, trace_mul_cycle,hs,trace_mul_comm]
  have val : (Z * E).trace.re = p * (V * E).trace.re := by
    rw [← cut Z,he,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,cut]
  have h₁ := abs_le.mp (frame_trace_le hz.1.1 hy.1.1 (hz.2.trans hy.2.symm) ht)
  have h₂ := abs_le.mp (frame_trace_le hv.1.1 hw.1.1 (hv.2.trans hw.2.symm) ht)
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,val] at h₁
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at h₂
  rw [abs_le]
  constructor
  · linarith only [h₁.2,mul_le_mul_of_nonneg_left h₂.1 hp]
  · linarith only [h₁.1,mul_le_mul_of_nonneg_left h₂.2 hp]

noncomputable def outerSampleP : Sq (Fin 3) := diagonal ![0,0,1]
noncomputable def outerSampleQ : Sq (Fin 3) := diagonal ![0,1,1]

theorem outer_sample_source :
    outerSampleP.IsHermitian ∧ outerSampleP * outerSampleP = outerSampleP ∧
      outerSampleP * anchorInput 0 * outerSampleP = 0 ∧ supportedIn (1-outerSampleP) (anchorInput 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [outerSampleP,diagonal_apply,conjTranspose_apply]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [outerSampleP,diagonal_apply,diagonal_mul]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [outerSampleP,anchorInput,diagonal_apply,diagonal_mul,mul_diagonal]
  · apply domain_of_scaled (x := 1/2) (by norm_num)
    have h : anchorInput 0 = (((1/2:ℝ) : ℂ) • (1-outerSampleP)) := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [outerSampleP,anchorInput,diagonal_apply,Matrix.one_apply]
    rw [h,sub_self]
    exact PosSemidef.zero

theorem outer_sample_target :
    outerSampleQ.IsHermitian ∧ outerSampleQ * outerSampleQ = outerSampleQ ∧
      outerSampleQ * anchorGoal 0 * outerSampleQ = 0 ∧ supportedIn (1-outerSampleQ) (anchorGoal 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [outerSampleQ,diagonal_apply,conjTranspose_apply]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [outerSampleQ,diagonal_apply,diagonal_mul]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [outerSampleQ,anchorGoal,diagonal_apply,diagonal_mul,mul_diagonal]
  · apply domain_of_le
    have h : anchorGoal 0 = 1 - outerSampleQ := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [outerSampleQ,anchorGoal,diagonal_apply,Matrix.one_apply]
    rw [h,sub_self]
    exact PosSemidef.zero

theorem outer_sample_proportional (i : Fin 3) :
    outerSampleP * anchorInput i * outerSampleP =
      (outerSampleP * anchorInput i * outerSampleP).trace.re • outerSampleP := by
  ext j k : 1
  fin_cases j <;> fin_cases k <;>
    norm_num [outerSampleP, Matrix.trace, diag_apply, Fin.sum_univ_three, diagonal_apply,
      mul_diagonal, diagonal_mul, Complex.real_smul]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (anchor_input_state i).1.diag_nonneg).2.symm

theorem outer_sample_interior (i : Fin 3) :
    anchorGoal i = (1 - (outerSampleQ * anchorGoal i * outerSampleQ).trace.re) • anchorGoal 0 +
      outerSampleQ * anchorGoal i * outerSampleQ := by
  ext j k : 1
  fin_cases j <;> fin_cases k <;>
    norm_num [outerSampleQ,anchorGoal,Matrix.trace,diag_apply,Fin.sum_univ_three,diagonal_apply,
      mul_diagonal,diagonal_mul,Complex.real_smul,Complex.add_re]
  fin_cases i <;> norm_num

theorem outer_cut_example {Z : Fin 3 → Sq (Fin 3)} (hz : ∀ i, IsQuantumState (Z i))
    (ho : ∀ i j (c : ℝ), 0 ≤ c →
      (c • (outerSampleP * anchorInput j * outerSampleP) -
        outerSampleP * anchorInput i * outerSampleP).PosSemidef →
      (c • (outerSampleQ * Z j * outerSampleQ) - outerSampleQ * Z i * outerSampleQ).PosSemidef) :
    ∃ i, 1/50 ≤ traceDist (Z i) (anchorGoal i) (hz i).1.1 (anchor_goal_state i).1.1 := by
  let P : Sq (Fin 3) := diagonal ![0,0,1]
  let Q : Sq (Fin 3) := diagonal ![0,1,1]
  have hq : Qᴴ = Q := outer_sample_target.1.eq
  have hb (i : Fin 3) : (Q * Z i * Q).PosSemidef := by
    simpa only [hq] using (hz i).1.mul_mul_conjTranspose_same Q
  have same : P * anchorInput 1 * P = (1:ℝ) • (P * anchorInput 2 * P) := by
    rw [one_smul]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [P,anchorInput,diagonal_mul,mul_diagonal,diagonal_apply]
  have g := outer_cut_ratio (C := fun i => P * anchorInput i * P)
    (B := fun i => Q * Z i * Q) hb ho (i := 1) (j := 2) zero_le_one same
  rw [one_smul] at g
  have e := congrArg (fun M : Sq (Fin 3) => (M 1 1).re) g
  simp [Q,diagonal_mul,mul_diagonal] at e
  obtain ⟨_,e₁,e₂⟩ := anchor_events
  by_contra! hlt
  have a := abs_lt.mp ((row_event_distance (hz 1) (anchor_goal_state 1) 1).trans_lt (hlt 1))
  have b := abs_lt.mp ((row_event_distance (hz 2) (anchor_goal_state 2) 1).trans_lt (hlt 2))
  rw [e₁,e] at a
  rw [e₂] at b
  linarith only [a.1,b.2]

end QuantumCommon
