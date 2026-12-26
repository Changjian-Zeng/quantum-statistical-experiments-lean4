import QuantumCommon.SynthesisCore

/-! Separating two states, with an exact null probability for one-sided support tests. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E X Y : Matrix ι ι ℂ}

def BinaryEffect (E : Matrix ι ι ℂ) : Prop := E.PosSemidef ∧ (1-E).PosSemidef

omit [Fintype ι] in
theorem BinaryEffect.compl (he : BinaryEffect E) : BinaryEffect (1-E) :=
  ⟨he.2, by rw [sub_sub_cancel]; exact he.1⟩

theorem state_effect (hx : IsQuantumState X) : BinaryEffect X :=
  ⟨hx.1, psd_le_one_of_trace_re_le_one hx.1 (by rw [hx.2]; simp)⟩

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

/-- Either X or the complementary effect of Y strictly prefers X. -/
theorem binary_distinguish (hx : IsQuantumState X) (hy : IsQuantumState Y) (h : X ≠ Y) :
    ∃ E, BinaryEffect E ∧ (E * Y).trace.re < (E * X).trace.re := by
  by_contra! hall
  have hp := hall X (state_effect hx)
  have hq := hall (1-Y) (state_effect hy).compl
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
    trace_sub,trace_sub,hx.2,hy.2,Complex.sub_re,Complex.sub_re] at hq
  have hneq : ((X-Y)ᴴ * (X-Y)).trace ≠ 0 :=
    mt trace_conjTranspose_mul_self_eq_zero_iff.mp (sub_ne_zero.mpr h)
  have hz := (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg)
  have hpos : 0 < ((X-Y)ᴴ * (X-Y)).trace.re :=
    lt_of_le_of_ne hz.1 (fun eq => hneq (Complex.ext eq.symm hz.2.symm))
  rw [conjTranspose_sub, hx.1.isHermitian.eq, hy.1.isHermitian.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at hpos
  linarith

/-- The complementary projection of the second support is a one-sided test. -/
theorem binary_support (hx : IsQuantumState X) (_hy : IsQuantumState Y)
    (h : ¬ LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    ∃ E, BinaryEffect E ∧ 0 < (E * X).trace.re ∧ (E * Y).trace.re = 0 := by
  obtain ⟨K,hk,hproj⟩ := orthogonalSection Y
  let E := 1 - Y*K
  have he : BinaryEffect E := by
    have hh : (Y*K)ᴴ = Y*K := by
      have hh := congrArg Matrix.conjTranspose hproj
      rw [conjTranspose_mul,conjTranspose_conjTranspose,hproj] at hh
      exact hh.symm
    have heq : Eᴴ * E = E := by
      unfold E
      rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
        Matrix.mul_sub,Matrix.mul_one,hproj,hh,sub_self,sub_zero]
    refine ⟨heq ▸ Matrix.posSemidef_conjTranspose_mul_self E, ?_⟩
    rw [show 1 - E = Y*K from sub_sub_cancel _ _]
    exact hproj ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have hxe : E * X ≠ 0 := by
    intro hz
    apply h
    unfold E at hz
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hz
    rintro _ ⟨v,rfl⟩
    refine ⟨(K * X) *ᵥ v, ?_⟩
    change Y *ᵥ _ = X *ᵥ v
    rw [Matrix.mulVec_mulVec, ← hz]
  have hn := mt (positive_trace_product he.1 hx.1).2.mp hxe
  refine ⟨E, he, lt_of_le_of_ne (he.prob hx).1 ?_, ?_⟩
  · intro eq
    exact hn ((he.trace_real hx).trans (by rw [← eq, Complex.ofReal_zero]))
  · unfold E
    rw [Matrix.sub_mul, Matrix.one_mul, hk, sub_self, trace_zero, Complex.zero_re]

end QuantumCommon
