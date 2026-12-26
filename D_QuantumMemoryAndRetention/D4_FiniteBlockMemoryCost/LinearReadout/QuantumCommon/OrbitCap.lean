import QuantumCommon.GapRange
import QuantumCommon.SignedTest

/-! Testing a compressed positive matrix against a positive observable. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {E X M : Matrix F F ℂ} {p : ℝ}

/-- A single branch is bounded by its trace times the observable on its range. -/
theorem orbit_cap (he : E.IsHermitian) (hi : E * E = E)
    (hx : X.PosSemidef) (hm : M.PosSemidef) (hp : X.trace.re = p) :
    (M * (E * X * E)).trace.re ≤ p * (M * E).trace.re := by
  have hs : ((p : ℂ) • (1 : Matrix F F ℂ) - X).PosSemidef := by
    rw [← hp]
    exact psd_le_trace_re_smul_one hx
  have hc := hs.conjTranspose_mul_mul_same E
  rw [he.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hi] at hc
  have h := (Complex.le_def.mp (positive_trace_product hm hc).1).1
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at h
  exact sub_nonneg.mp h

/-- The trace of an orthogonal projection counts its range coordinates,
including for a zero projection or a zero-dimensional ambient space. -/
theorem orbit_trace_rank (he : E.IsHermitian) (hi : E * E = E) :
    E.trace.re = (E.rank : ℝ) := by
  obtain ⟨b,hb,T,R,ht,hE,hr⟩ := gap_range_rank E
  have hr' := hr 1 Matrix.PosDef.one
  rw [Matrix.mul_one] at hr'
  let V := Rᴴ * (R * Rᴴ)⁻¹
  have hv : R * V = 1 := by
    unfold V
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hr'.isUnit)
  have hv' : E * V = T := by rw [hE, Matrix.mul_assoc, hv, Matrix.mul_one]
  have he' : E * T = T := by rw [← hv', ← Matrix.mul_assoc, hi]
  have ht' : Tᴴ * E = Tᴴ := by
    simpa only [conjTranspose_mul, he.eq] using congrArg Matrix.conjTranspose he'
  have hrank : E.rank = b := by
    refine le_antisymm ?_ hb
    rw [hE]
    exact (Matrix.rank_mul_le_left T R).trans (by simpa using Matrix.rank_le_card_width T)
  have hrT : Tᴴ = R := by rw [← ht', hE, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  rw [hrank, hE, ← hrT, Matrix.trace_mul_comm, ht]
  simp

theorem orbit_cap_bound (he : E.IsHermitian) (hi : E * E = E)
    (_hm : M.PosSemidef) {L : ℝ} (h : M ≤ (L : ℂ) • (1 : Matrix F F ℂ)) :
    (M * E).trace.re ≤ L * E.rank := by
  have hp : E.PosSemidef := by
    simpa only [he.eq, hi] using Matrix.posSemidef_conjTranspose_mul_self E
  have hs := (Complex.le_def.mp
    (positive_trace_product ((loewnerLE_iff_le _ _).mpr h) hp).1).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, orbit_trace_rank he hi] at hs
  exact sub_nonneg.mp hs

end QuantumCommon
