import QuantumErasure.Readout
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E X Y : Matrix ι ι ℂ}

def BinaryEffect (E : Matrix ι ι ℂ) : Prop := E.PosSemidef ∧ (1-E).PosSemidef

theorem positive_trace_product (he : E.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ (E * X).trace ∧ ((E * X).trace = 0 ↔ E * X = 0) := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [Matrix.star_eq_conjTranspose] at hA hB
  have ht : (E * X).trace = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
    rw [hA,hB,trace_mul_cycle',conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  refine ⟨ht.symm ▸ (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg, ?_, ?_⟩
  · intro hz
    rw [ht,trace_conjTranspose_mul_self_eq_zero_iff] at hz
    rw [hA,hB,Matrix.mul_assoc,← Matrix.mul_assoc A, hz, Matrix.zero_mul, Matrix.mul_zero]
  · intro hz
    rw [hz, trace_zero]

theorem BinaryEffect.trace_real (he : BinaryEffect E) (hx : IsQuantumState X) :
    (E * X).trace = ((E * X).trace.re : ℂ) := by
  exact Complex.ext rfl (Complex.le_def.mp (positive_trace_product he.1 hx.1).1).2.symm

theorem BinaryEffect.prob (he : BinaryEffect E) (hx : IsQuantumState X) :
    0 ≤ (E * X).trace.re ∧ (E * X).trace.re ≤ 1 := by
  refine ⟨(Complex.le_def.mp (positive_trace_product he.1 hx.1).1).1, ?_⟩
  have h := (Complex.le_def.mp (positive_trace_product he.2 hx.1).1).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hx.2, Complex.sub_re,
    Complex.one_re, Complex.zero_re] at h
  exact sub_nonneg.mp h

end
section
variable {F : Type} [Fintype F] [DecidableEq F]
  {R Z Y : Matrix F F ℂ} {ε a : ℝ}

def waveError (Z Y : Matrix F F ℂ) (ε : ℝ) : Prop :=
  ∀ M : Matrix F F ℂ, M.PosSemidef → M ≤ 1 →
    (M * Z).trace.re ≤ (M * Y).trace.re + ε

theorem wave_error_of_remainder
    (h : ∃ E : Matrix F F ℂ, E.PosSemidef ∧ Z ≤ Y + E ∧ E.trace.re ≤ ε) :
    waveError Z Y ε := by
  obtain ⟨E, he, hz, ht⟩ := h
  intro M hp hm
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hz)
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hm)
  have h₁ := (Complex.le_def.mp (positive_trace_product hp hd).1).1
  have h₂ := (Complex.le_def.mp (positive_trace_product hs he).1).1
  rw [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re, Complex.zero_re] at h₁
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, Complex.zero_re] at h₂
  exact (sub_nonneg.mp h₁).trans (add_le_add le_rfl ((sub_nonneg.mp h₂).trans ht))

theorem wave_error_half (hd : (Z - Y).IsHermitian) (ht : Z.trace.re = Y.trace.re)
    (he : (∑ i, |hd.eigenvalues i|) / 2 ≤ ε) : waveError Z Y ε := by
  let U := hd.eigenvectorUnitary.val
  let p := hd.eigenvalues
  let q := fun i => (|p i| + p i) / 2
  let D := fun a : F → ℝ => diagonal (fun i => (a i : ℂ))
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have hs : Z - Y = U * D p * Uᴴ := hd.spectral_theorem
  have tr (a : F → ℝ) : (U * D a * Uᴴ).trace.re = ∑ i, a i := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    simp only [D, trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have hp : ∑ i, p i = 0 := by
    rw [← tr, ← hs, trace_sub, Complex.sub_re, ht, sub_self]
  have hq : (D q).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨div_nonneg (neg_le_iff_add_nonneg.mp (neg_le_abs (p i)))
      (by norm_num), rfl⟩
  have hdiff : (D q - D p).PosSemidef := by
    unfold D
    rw [diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_sub]
    refine Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ?_, rfl⟩
    unfold q
    linarith [le_abs_self (p i)]
  refine wave_error_of_remainder ⟨U * D q * Uᴴ, hq.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [add_comm Y, ← sub_le_iff_le_add, hs, ← sub_nonneg, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (hdiff.mul_mul_conjTranspose_same U).nonneg
  · rw [tr]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, hp, add_zero]
    exact he

end
section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem spin_half_of_part (Z W : Matrix X X ℂ) {ε : ℝ}
    (hd : (Z-W).IsHermitian) (ht : Z.trace.re = W.trace.re)
    (h : ∃ E : Matrix X X ℂ, E.PosSemidef ∧ E.trace.re ≤ ε ∧ Z ≤ W + E) :
    (∑ i, |hd.eigenvalues i|)/2 ≤ ε := by
  obtain ⟨E,hE,htr,hw⟩ := h
  let U := hd.eigenvectorUnitary.val
  let p := hd.eigenvalues
  let D := diagonal (fun i => (p i : ℂ))
  let q := fun i => ((Uᴴ * E * U) i i).re
  have hu : Uᴴ * U = 1 := hd.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hd.eigenvectorUnitary.property.2
  have hs : Z - W = U * D * Uᴴ := hd.spectral_theorem
  have hp : ∑ i, p i = 0 := by
    have hz : (Z-W).trace.re = 0 := by rw [trace_sub, Complex.sub_re, ht, sub_self]
    rw [hs, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hz
    simpa only [D, trace_diagonal, Complex.re_sum, Complex.ofReal_re] using hz
  have hq : ∑ i, q i = E.trace.re := by
    have he : (Uᴴ * E * U).trace = E.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [q, ← Complex.re_sum]
    exact congrArg Complex.re he
  rw [add_comm W, ← sub_le_iff_le_add] at hw
  have h₀ := hE.conjTranspose_mul_mul_same U
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hw)).conjTranspose_mul_mul_same U
  have heq : Uᴴ * (Z-W) * U = D := by
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, heq] at h₁
  have hsum : ∑ i, (|p i| + p i)/2 ≤ ∑ i, q i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ q i := (Complex.nonneg_iff.mp (h₀.diag_nonneg (i := i))).1
    have h1 : 0 ≤ q i - p i := by
      simpa only [D, Matrix.sub_apply, diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, q]
        using (Complex.nonneg_iff.mp (h₁.diag_nonneg (i := i))).1
    rcases le_total 0 (p i) with hi | hi
    · rw [abs_of_nonneg hi]
      linarith
    · rw [abs_of_nonpos hi]
      linarith
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp, add_zero, hq] at hsum
  exact hsum.trans htr

end
end MultipleDecisions
