import NcReset
import NcRepInverse
import QuantumCommon.CalibMix

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]
    {P : Matrix T T ℝ} {W Z : T → Sq O} {L r : ℝ} {m : ℕ}

open scoped Matrix.Norms.Operator in
theorem delta_inverse (hp : ‖P - 1‖ ≤ 1/2) :
    IsUnit P.det ∧ ∀ i, (∑ j, |P⁻¹ i j|) ≤ 2 := by
  obtain ⟨hu,_,hl⟩ := rep_inverse hp le_rfl
  exact ⟨hu,fun i => (rep_row_le P⁻¹ i).trans (by linarith)⟩

theorem delta_exp (hr : 0 < r) (hL : 1 + Real.log r⁻¹ ≤ L) (hm : 3 ≤ m) :
    2 * Real.exp (-L*m) ≤ (1/2:ℝ)*r^m := by
  rw [Real.log_inv] at hL
  have hs := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) m)
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hh : Real.exp 3 * Real.exp (-L*m) ≤ r^m := by
    conv_rhs => rw [← Real.exp_log hr,← Real.exp_nat_mul]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hh' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 3)
    (Real.exp_pos (-L*m)).le
  linarith

omit [DecidableEq O] in
theorem delta_support (hu : IsUnit P.det) (hw : ∀ i, W i * W i = W i)
    (hp : ∀ i j, P i j ≠ 0 → W i * W j = W j)
    (hz : ∀ i, W i * Z i = Z i) (i : T) :
    W i * reportMix P⁻¹ Z i = reportMix P⁻¹ Z i := by
  have hinv := calib_inverse_pattern (fun i j => W i * W j = W j) hw
    (fun i j k hij hjk => by rw [← hjk,← Matrix.mul_assoc,hij]) P hu hp
  unfold reportMix
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : P⁻¹ i j = 0
  · simp [h]
  rw [Matrix.mul_smul,← hz j,← Matrix.mul_assoc,hinv i j h]

open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

omit [DecidableEq T] [DecidableEq O] [Fintype O] in
theorem delta_star (P : Matrix T T ℝ) (hz : ∀ i, (Z i)ᴴ = Z i) (i : T) :
    (reportMix P Z i)ᴴ = reportMix P Z i := by
  simp only [reportMix,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,hz]

omit [DecidableEq T] [DecidableEq O] in
theorem delta_trace (P : Matrix T T ℝ) (hz : ∀ i, (Z i).trace = 0) (i : T) :
    (reportMix P Z i).trace = 0 := by
  simp [reportMix,trace_sum,trace_smul,hz]

omit [DecidableEq T] in
theorem delta_norm {b : ℝ} (hb : 0 ≤ b) (hp : ∀ i, (∑ j, |P i j|) ≤ 2)
    (hz : ∀ i, ‖Z i‖ ≤ b) (i : T) :
    ‖reportMix P Z i‖ ≤ 2*b := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, |P i j| * b := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ ≤ 2*b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hp i) hb

theorem delta_mix (hd : open scoped Matrix.Norms.Operator in ‖P - 1‖ ≤ 1/2)
    (hw : ∀ i, W i * W i = W i) (hp : ∀ i j, P i j ≠ 0 → W i * W j = W j)
    (hz : ∀ i, W i * Z i = Z i) (ha : ∀ i, (Z i)ᴴ = Z i)
    (ht : ∀ i, (Z i).trace = 0) (hn : ∀ i, ‖Z i‖ ≤ Real.exp (-L*m)) :
    reportMix P (reportMix P⁻¹ Z) = Z ∧
    ∀ i, W i * reportMix P⁻¹ Z i = reportMix P⁻¹ Z i ∧
      (reportMix P⁻¹ Z i)ᴴ = reportMix P⁻¹ Z i ∧ (reportMix P⁻¹ Z i).trace = 0 ∧
      ‖reportMix P⁻¹ Z i‖ ≤ 2 * Real.exp (-L*m) := by
  obtain ⟨hu,hb⟩ := delta_inverse hd
  refine ⟨?_,fun i => ⟨delta_support hu hw hp hz i,delta_star _ ha i,delta_trace _ ht i,
    delta_norm (Real.exp_pos _).le hb hn i⟩⟩
  rw [report_mix_mul,Matrix.mul_nonsing_inv P hu,report_mix_id]

end NoncommutingTargetRates
