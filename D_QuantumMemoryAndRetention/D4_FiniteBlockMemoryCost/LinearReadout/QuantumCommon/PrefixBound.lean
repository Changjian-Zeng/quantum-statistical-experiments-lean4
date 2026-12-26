import QuantumCommon.SignedTest
import QuantumCommon.OrbitSplit

/-! A binary test controls the trace overlap of two effects. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F]
    {A B E P Q : Matrix F F ℂ} {τ p q u : ℝ}

private theorem prefix_squeeze (he : E.PosSemidef) (he' : E ≤ 1) (hb : B ≤ 1) :
    E * B * E ≤ E := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr he')
  have hc := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)
  have h := ((hc.conjTranspose_mul_mul_same E).add
    (hd.conjTranspose_mul_mul_same E)).add (he.conjTranspose_mul_mul_same (1-E))
  rw [he.isHermitian.eq, hd.isHermitian.eq] at h
  apply sub_nonneg.mp
  convert h.nonneg using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private theorem prefix_pair_mono (ha : A.PosSemidef) (h : P ≤ Q) :
    (A * P).trace.re ≤ (A * Q).trace.re := by
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have ht := (Complex.le_def.mp (positive_trace_product ha hs).1).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Complex.zero_re] at ht
  exact sub_nonneg.mp ht

/-- The test and both effects may be singular and need not commute. -/
theorem prefix_overlap (ha : A.PosSemidef) (ha' : A ≤ 1)
    (hb : B.PosSemidef) (hb' : B ≤ 1) (he : E.PosSemidef) (he' : E ≤ 1) :
    (A * B).trace.re ≤ 2 * ((E * A).trace.re + ((1-E) * B).trace.re) := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr he')
  have hd' : 1 - E ≤ 1 := sub_le_self _ he.nonneg
  have hs := orbit_split he.isHermitian hb ha ha' (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have h₁ := prefix_pair_mono ha (prefix_squeeze he he' hb')
  rw [trace_mul_comm A E] at h₁
  have h₂ := prefix_pair_mono hb
    (prefix_squeeze hd hd' (le_refl (1 : Matrix F F ℂ)))
  rw [Matrix.mul_one, trace_mul_comm B (1-E), trace_mul_comm B ((1-E)*(1-E)),
    Matrix.mul_assoc] at h₂
  have h₃ : ((1-E) * B * (1-E)).trace = ((1-E) * ((1-E) * B)).trace :=
    trace_mul_comm _ _
  rw [h₃] at hs
  linarith only [hs, h₁, h₂]

private theorem prefix_scaled (he : E.PosSemidef) (hP : (p : ℂ) • A ≤ P) :
    p * (E * A).trace.re ≤ (E * P).trace.re := by
  have h := prefix_pair_mono he hP
  rwa [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h

/-- A large overlap gives a lower bound for the weighted error of every test. -/
theorem prefix_bound (ha : A.PosSemidef) (ha' : A ≤ 1)
    (hb : B.PosSemidef) (hb' : B ≤ 1) (he : E.PosSemidef) (he' : E ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hP : (p : ℂ) • A ≤ P) (hQ : (q : ℂ) • B ≤ Q) (ht : τ^2 ≤ (A * B).trace.re) :
    τ^2 * min p (u*q) ≤ 2 * ((E * P).trace.re + u * ((1-E) * Q).trace.re) := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr he')
  have h₁ := (Complex.le_def.mp (positive_trace_product he ha).1).1
  have h₂ := (Complex.le_def.mp (positive_trace_product hd hb).1).1
  have hm : 0 ≤ min p (u*q) := le_min hp (mul_nonneg hu hq)
  have hl := mul_le_mul_of_nonneg_right
    (ht.trans (prefix_overlap ha ha' hb hb' he he')) hm
  have hA := (mul_le_mul_of_nonneg_right (min_le_left p (u*q)) h₁).trans
    (prefix_scaled he hP)
  have hB := mul_le_mul_of_nonneg_right (min_le_right p (u*q)) h₂
  have hC := mul_le_mul_of_nonneg_left (prefix_scaled hd hQ) hu
  linarith only [hl, hA, hB, hC]

end QuantumCommon
