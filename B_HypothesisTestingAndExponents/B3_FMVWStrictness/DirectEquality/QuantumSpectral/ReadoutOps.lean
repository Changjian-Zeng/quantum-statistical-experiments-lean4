import QuantumSpectral.StrongBase
import QuantumSpectral.TensorConcat

/-! Effects on independent blocks and their acceptance probabilities. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n k : ℕ} {f g : Space m → ℝ}

theorem Readout.trial (hf : Readout m n f) : Trial m n f := by
  obtain ⟨T, ht, et⟩ := hf
  exact ⟨T, ht.1, et⟩

theorem Readout.nonneg (hf : Readout m n f) {Z : Space m} (hz : Z.PosSemidef) :
    0 ≤ f Z := by
  obtain ⟨T, ht, et⟩ := hf
  rw [et Z hz]
  exact trace_pair (tensor_positive hz n) ht.1

theorem Readout.bounds (hf : Readout m n f) {Z : Space m} (hz : Z.PosSemidef)
    (ht : Z.trace = 1) : f Z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hf.nonneg hz, ?_⟩
  obtain ⟨T, hT, et⟩ := hf
  have h := trace_pair (tensor_positive hz n) hT.2
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, matTensorPow_trace,
    ht, one_pow, Complex.one_re] at h
  rw [et Z hz]
  exact sub_nonneg.mp h

theorem Readout.scale (hf : Readout m n f) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Readout m n (fun Z => c * f Z) := by
  obtain ⟨T, ht, et⟩ := hf
  have h0 : Eff (0 : Space (m^n)) :=
    ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩
  refine ⟨c • T, ?_, fun Z hz => ?_⟩
  · have h := effect_convex (m^n) ht h0 hc.1 (sub_nonneg.mpr hc.2)
      (add_sub_cancel _ _)
    rw [smul_zero, add_zero] at h
    exact h
  · simp only [et Z hz, expectation, Matrix.mul_smul, trace_smul, Complex.smul_re,
      smul_eq_mul]

theorem readout_one (m n : ℕ) : Readout m n (fun Z => Z.trace.re ^ n) := by
  refine ⟨1, ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩, fun Z hz => ?_⟩
  have tr : Z.trace = (Z.trace.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hz.trace_nonneg).2.symm
  change Z.trace.re ^ n = _
  rw [expectation, Matrix.mul_one, matTensorPow_trace]
  conv_rhs => rw [tr, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem tensor_effect {T : Space m} {U : Space k} (ht : Eff T) (hu : Eff U) :
    Eff (matTensor T U) := by
  have hs : 1 - matTensor T U = matTensor (1-T) (1 : Space k) + matTensor T (1-U) := by
    rw [sub_eq_iff_eq_add, add_assoc, ← matTensor_add_right, sub_add_cancel,
      ← matTensor_add_left, sub_add_cancel, matTensor_one]
  refine ⟨tensor_pair_positive ht.1 hu.1, ?_⟩
  rw [hs]
  exact (tensor_pair_positive ht.2 PosSemidef.one).add (tensor_pair_positive ht.1 hu.2)

private theorem reindex_effect {T : Space m} (ht : Eff T) (e : Fin k ≃ Fin m) :
    Eff (T.submatrix e e) := by
  have he : 1 - T.submatrix e e = (1-T).submatrix e e := by
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  exact ⟨ht.1.submatrix e, he.symm ▸ ht.2.submatrix e⟩

theorem Readout.mul (hf : Readout m n f) (hg : Readout m k g) :
    Readout m (n+k) (fun Z => f Z * g Z) := by
  obtain ⟨T, ht, et⟩ := hf
  obtain ⟨U, hu, eu⟩ := hg
  let e := concatIndex m n k
  refine ⟨_, reindex_effect (tensor_effect ht hu) e, fun Z hz => ?_⟩
  have tr (A : Space (m^n * m^k)) : (A.submatrix e e).trace = A.trace :=
    Equiv.sum_comp e (fun i => A i i)
  change f Z * g Z = _
  rw [et Z hz, eu Z hz]
  conv_rhs => unfold expectation
  rw [tensor_concat, submatrix_mul_equiv, tr, matTensor_mul, matTensor_trace,
    trace_expectation (tensor_positive hz n) ht.1, trace_expectation (tensor_positive hz k) hu.1,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Readout.pow (hf : Readout m n f) (k : ℕ) :
    Readout m (n*k) (fun Z => f Z ^ k) := by
  induction k with
  | zero => simpa using readout_one m 0
  | succ k ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using ih.mul hf

end QuantumSpectral
