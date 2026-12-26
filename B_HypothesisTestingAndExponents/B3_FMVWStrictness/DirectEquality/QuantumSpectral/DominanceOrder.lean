import QuantumSpectral.TensorDominance

/-! Matrix domination tested against arbitrary positive tensor observables. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {I : Type} [Fintype I]

theorem expectation_weighted (X : I → Space m) (T : Space m) (w : I → ℝ) :
    expectation (∑ i, w i • X i) T = ∑ i, w i * expectation (X i) T := by
  simp only [expectation, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

variable {A : I → Space m} {C : Space m}

theorem mixed_iff_trials (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    {n : ℕ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    MixedDom A C n w ↔ ∀ f : Space m → ℝ, Trial m n f → f C ≤ ∑ i, w i * f (A i) := by
  have hp := sum_psd (fun i => w i • matTensorPow (A i) n)
    (fun i => (tensor_positive (ha i) n).smul (hw i))
  rw [MixedDom, test_order (tensor_positive hc n) hp]
  constructor
  · rintro h f ⟨T,ht,e⟩
    have b := h T ht
    rw [expectation_weighted] at b
    simpa only [e C hc, fun i => e (A i) (ha i)] using b
  · intro h T ht
    rw [expectation_weighted]
    exact h (fun Z => expectation (matTensorPow Z n) T) ⟨T,ht,fun _ _ => rfl⟩

theorem fixed_iff_prior (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef) :
    FixedDom A C ↔ CommonPrior A C := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun n => (mixed_iff_trials ha hc hw.1).mp (h n)⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun n => (mixed_iff_trials ha hc hw.1).mpr (h n)⟩

theorem sparse_iff_trials (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef) :
    SparseDom A C ↔ SparseTrials A C := by
  have each (ε : ℝ) (n : ℕ) :
      matTensorPow C n ≤ scale ε n • ∑ i, matTensorPow (A i) n ↔
      ∀ f : Space m → ℝ, Trial m n f → f C ≤ scale ε n * ∑ i, f (A i) := by
    simpa only [MixedDom, Finset.mul_sum, Finset.smul_sum] using
      (mixed_iff_trials ha hc (n := n) (w := fun _ => scale ε n) (fun _ => (scale_pos ε n).le))
  exact ⟨fun h ε hε => (h ε hε).mono fun n => (each ε n).mp,
    fun h ε hε => (h ε hε).mono fun n => (each ε n).mpr⟩

theorem varying_sparse (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (h : VaryingDom A C) : SparseDom A C := by
  apply (sparse_iff_trials ha hc).mpr
  intro ε hε
  apply Eventually.frequently
  refine Eventually.of_forall fun n f hf => ?_
  obtain ⟨w,hw,mix⟩ := h n
  refine ((mixed_iff_trials ha hc hw.1).mp mix f hf).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hf.nonneg (ha i))
  have one : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  exact one.trans (Real.one_le_exp (by positivity))

end QuantumSpectral
