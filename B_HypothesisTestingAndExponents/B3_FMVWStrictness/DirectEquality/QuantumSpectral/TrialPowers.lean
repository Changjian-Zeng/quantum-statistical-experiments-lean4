import QuantumSpectral.TensorConcat
import Mathlib.Analysis.Matrix.PosDef

/-! Repeating one positive test and filling arbitrary remaining positions with identity. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped ComplexOrder MatrixOrder

variable {m n : ℕ} {f : Space m → ℝ}

theorem trial_trace (m k : ℕ) : Trial m k (fun Z => Z.trace.re ^ k) := by
  refine ⟨1, PosSemidef.one, fun Z hz => ?_⟩
  have tr : Z.trace = (Z.trace.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hz.trace_nonneg).2.symm
  change Z.trace.re ^ k = _
  rw [expectation, Matrix.mul_one, matTensorPow_trace]
  conv_rhs => rw [tr, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem trial_power (hf : Trial m n f) (k : ℕ) :
    Trial m (n*k) (fun Z => (f Z)^k) := by
  induction k with
  | zero => simpa using trial_trace m 0
  | succ k ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using trial_mul ih hf

theorem trial_pad (_hn : 0 < n) (hf : Trial m n f) (N : ℕ) :
    Trial m N (fun Z => (f Z)^(N/n) * Z.trace.re^(N%n)) := by
  have h := trial_mul (trial_power hf (N/n)) (trial_trace m (N%n))
  rwa [Nat.div_add_mod] at h

theorem positive_trace_of_trial {Z : Space m} (hz : Z.PosSemidef)
    (hn : 0 < n) (hf : Trial m n f) (h : 0 < f Z) : 0 < Z.trace.re := by
  have tr := Complex.nonneg_iff.mp hz.trace_nonneg
  refine tr.1.lt_of_ne fun he => ?_
  have zero : Z.trace = 0 := Complex.ext he.symm tr.2.symm
  have law : matTensorPow Z n = 0 := (tensor_positive hz n).trace_eq_zero_iff.mp
    (by rw [matTensorPow_trace,zero,zero_pow hn.ne'])
  obtain ⟨T,_,e⟩ := hf
  rw [e Z hz,expectation,law,Matrix.zero_mul,trace_zero,Complex.zero_re] at h
  exact lt_irrefl _ h

end QuantumSpectral
