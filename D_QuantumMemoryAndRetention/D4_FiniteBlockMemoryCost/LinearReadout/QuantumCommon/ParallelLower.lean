import Tensor
import Mathlib.Tactic.Abel

/-! A dimension-independent lower estimate for the trace of the parallel sum.
The comparison operator may have deficient support. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Z : QCert.Sq I}

private theorem parallel_below (ha : A.PosDef) (hb : B.PosDef) {L : Sq I}
    (hl : L.IsHermitian) (he : L * (A⁻¹+B⁻¹) = 1) : (A-L).PosSemidef := by
  have h₁ := ha.posSemidef.inv.mul_mul_conjTranspose_same (A-L)
  have h₂ := hb.posSemidef.inv.mul_mul_conjTranspose_same L
  rw [(ha.1.sub hl).eq] at h₁
  rw [hl.eq] at h₂
  have hai := A.isUnit_iff_isUnit_det.mp ha.isUnit
  have hsum : L*A⁻¹*L + L*B⁻¹*L = L := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, he, Matrix.one_mul]
  have hw : (A-L)*A⁻¹*(A-L) + L*B⁻¹*L = A-L := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hai, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc L A⁻¹ A, Matrix.nonsing_inv_mul _ hai, Matrix.mul_one]
    calc
      _ = A-L + ((L * A⁻¹ * L + L * B⁻¹ * L) - L) := by abel
      _ = A-L := by rw [hsum, sub_self, add_zero]
  rw [← hw]
  exact h₁.add h₂

theorem parallel_lower (ha : A.PosDef) (hb : B.PosDef) (hz : Z.PosSemidef)
    (ht : Z.trace = 1) (c : ℝ) :
    ∃ L : QCert.Sq I, L.PosSemidef ∧ (A-L).PosSemidef ∧ (B-L).PosSemidef ∧
      2*c - c^2 * ((Z*A⁻¹*Z).trace.re + (Z*B⁻¹*Z).trace.re) ≤ L.trace.re := by
  let W := A⁻¹ + B⁻¹
  let L := W⁻¹
  have hw : W.PosDef := ha.inv.add hb.inv
  have hl : L.PosSemidef := hw.posSemidef.inv
  have hdet := W.isUnit_iff_isUnit_det.mp hw.isUnit
  have h₁ : L * W = 1 := Matrix.nonsing_inv_mul W hdet
  have h₂ : W * L = 1 := Matrix.mul_nonsing_inv W hdet
  refine ⟨L, hl, parallel_below ha hb hl.1 h₁, parallel_below hb ha hl.1 ?_, ?_⟩
  · rw [add_comm]
    exact h₁
  have hex : (L - c • Z).IsHermitian := by
    apply hl.1.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hz.1.eq]
  have h := hw.posSemidef.mul_mul_conjTranspose_same (L - c • Z)
  rw [hex.eq, Matrix.sub_mul, h₁, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc Z W L, h₂, Matrix.mul_one,
    Matrix.mul_smul, smul_sub, smul_smul] at h
  have he : Z*W*Z = Z*A⁻¹*Z + Z*B⁻¹*Z := by
    rw [show W = A⁻¹ + B⁻¹ from rfl, Matrix.mul_add, Matrix.add_mul]
  have hh := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rw [he] at hh
  have hreal (u : ℝ) (z : ℂ) : (u • z).re = u*z.re := by
    have ho : u • z = (u:ℂ)*z := RCLike.real_smul_eq_coe_mul (K := ℂ) u z
    rw [ho, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [trace_sub, trace_smul, trace_add, ht, Complex.sub_re, Complex.add_re,
    hreal, Complex.one_re] at hh
  linarith only [hh]

end QuantumCommon
