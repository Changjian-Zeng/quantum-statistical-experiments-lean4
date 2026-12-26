import QuantumFlags.PureExclusion
import QuantumFlags.FlagEquivalence

/-! A trace-distance bound on the first output suffices for exclusion
when the second output stays fixed. -/
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

/-- Each part of a traceless Hermitian matrix has trace equal to
one half of the trace norm of the matrix. -/
theorem trace_parts {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ)
    (hm : M.IsHermitian) (h0 : M.trace = 0) :
    ∃ A B : Matrix I I ℂ, M = A - B ∧ A.PosSemidef ∧ B.PosSemidef ∧
      A.trace.re = (CFC.abs M).trace.re / 2 ∧ B.trace.re = (CFC.abs M).trace.re / 2 := by
  have sa := Matrix.isHermitian_iff_isSelfAdjoint.mp hm
  have diff := CFC.posPart_sub_negPart M sa
  have total := CFC.posPart_add_negPart M sa
  refine ⟨M⁺, M⁻, diff.symm, (CFC.posPart_nonneg M).posSemidef,
    (CFC.negPart_nonneg M).posSemidef, ?_⟩
  have h : (M⁺).trace.re - (M⁻).trace.re = 0 := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, diff, h0, Complex.zero_re]
  rw [← total, Matrix.trace_add, Complex.add_re]
  constructor <;> linarith only [h]

private theorem padded_hermitian (D : Type) :
    (zeroPad D (target P)).IsHermitian := by
  have h := target_states.1.isHermitian.eq
  apply Matrix.ext
  intro i j
  cases i with
  | inl x =>
    cases j with
    | inl y => exact congrArg (fun M => M x y) h
    | inr y => simp [zeroPad]
  | inr x => cases j <;> simp [zeroPad]

/-- In any finite extension, a first output within the given trace
distance and the exact second output preclude such a common channel. -/
theorem no_pure_trace_radius {D : Type} [Fintype D] [DecidableEq D]
    (U : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (hdist : (CFC.abs (U - zeroPad D (target P))).trace.re / 2 ≤ 10 * eta) :
    ¬ HasPureReturn sourceLeft sourceRight U (zeroPad D (target Q)) := by
  have hP : (zeroPad D (target P)).trace = 1 := by
    simpa only [trace, diag, Fintype.sum_sum_type, zeroPad, Finset.sum_const_zero,
      add_zero] using (show (target P).trace = 1 from target_states.2.1)
  obtain ⟨A, B, diff, hA, hB, ta, tb⟩ := trace_parts (U - zeroPad D (target P))
    (hu.isHermitian.sub (padded_hermitian D)) (by rw [trace_sub, ht, hP, sub_self])
  rintro ⟨J, H, fj, dj, fh, dh, a, b, x, y, hf, R, fr, K, tp, l, r⟩
  exact no_pure_padded a b x y hf U A B hu ht diff hA hB
    (ta.le.trans hdist) (tb.le.trans hdist) K tp ⟨l, r⟩

end QuantumFlags
