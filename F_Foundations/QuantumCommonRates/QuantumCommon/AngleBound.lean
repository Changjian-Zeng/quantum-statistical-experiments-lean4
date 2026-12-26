import QuantumCommon.Core

/-! A channel-independent obstruction when just one measurement result
can occur under both hypotheses. No commutativity of the inputs is used. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem cross_diag (Φ : CPTPMap ι κ) (A B : Matrix ι ι ℂ) (k : κ) :
    (Φ.apply (B * Aᴴ) k k).re =
      ∑ t, ∑ i, ((Φ.kraus t * B) k i * star ((Φ.kraus t * A) k i)).re := by
  have h : Φ.apply (B * Aᴴ) = ∑ t, (Φ.kraus t * B) * (Φ.kraus t * A)ᴴ := by
    simp only [CPTPMap.apply, CPMap.apply, conjTranspose_mul, Matrix.mul_assoc]
  rw [h, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  rfl

private theorem kill_diag (Φ : CPTPMap ι κ) (A : Matrix ι ι ℂ) (k : κ)
    (ha : Φ.apply (A * Aᴴ) k k = 0) :
    ∀ t i, (Φ.kraus t * A) k i = 0 := by
  have h := cross_diag Φ A A k
  simp only [ha, Complex.zero_re, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg ‖(Φ.kraus t * A) k i‖)).mp h.symm
  intro t i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg ‖(Φ.kraus t * A) k i‖)).mp (hz t (Finset.mem_univ t)) i (Finset.mem_univ i)
  simpa using hi

/-- When only one coordinate can see both rows, and that coordinate has the
same weight r on both outputs, every input frame overlap has real part at most r. -/
theorem overlap_bound (A B : Matrix ι ι ℂ) (Φ : CPTPMap ι κ) (j : κ) (r : ℝ)
    (h0 : Φ.apply (A * Aᴴ) j j = (r : ℂ))
    (h1 : Φ.apply (B * Bᴴ) j j = (r : ℂ))
    (hz : ∀ k, k ≠ j → Φ.apply (A * Aᴴ) k k = 0 ∨ Φ.apply (B * Bᴴ) k k = 0) :
    (Aᴴ * B).trace.re ≤ r := by
  have hpriv (k : κ) (_ : k ∈ Finset.univ) (hk : k ≠ j) :
      (Φ.apply (B * Aᴴ) k k).re = 0 := by
    rw [cross_diag]
    rcases hz k hk with ha | hb
    · simp [kill_diag Φ A k ha]
    · simp [kill_diag Φ B k hb]
  rw [trace_mul_comm, ← Φ.apply_trace, trace, Complex.re_sum]
  simp only [diag_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) hpriv]
  have hc : ∀ x y : ℂ, (x * star y).re + (x * star y).re ≤
      (x * star x).re + (y * star y).re := by
    intro x y
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  have h : (Φ.apply (B * Aᴴ) j j).re + (Φ.apply (B * Aᴴ) j j).re ≤
      (Φ.apply (B * Bᴴ) j j).re + (Φ.apply (A * Aᴴ) j j).re := by
    simp only [cross_diag, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => hc _ _
  rw [h0, h1, Complex.ofReal_re] at h
  linarith

end QuantumCommon
