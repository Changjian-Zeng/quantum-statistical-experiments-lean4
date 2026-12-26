import PinTableData
import PinOrdLimitSpectral

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open StateWindow PinnedRates Real
open scoped MatrixOrder ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {P A : Sq I} {d η : ℝ} {K R : J → Sq I}

theorem apply_scaled (K : J → Sq I) (x : ℝ) (A : Sq I) :
    diffApply (x • K) A = x^2 • diffApply K A := by
  simp only [diffApply,Pi.smul_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,pow_two,Finset.smul_sum]

theorem adj_scaled (K : J → Sq I) (x : ℝ) (A : Sq I) :
    diffAdj (x • K) A = x^2 • diffAdj K A := by
  simp only [diffAdj,Pi.smul_apply,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,pow_two,Finset.smul_sum]

theorem apply_flip (K : J → Sq I) (A : Sq I) :
    diffApply (fun i => (K i)ᴴ) A = diffAdj K A := by
  simp only [diffApply,diffAdj,conjTranspose_conjTranspose]

theorem apply_mix (K R : J → Sq I) (a : A.PosSemidef) (d : ℝ) :
    d • diffApply (K+R) A ≤ (d*(1+d)) • diffApply K A + (1+d) • diffApply R A := by
  have p := diffApply_pos (d • K - R) a
  apply Matrix.le_iff.mpr
  convert p using 1
  simp only [diffApply,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,conjTranspose_add,conjTranspose_sub,
    conjTranspose_smul,star_trivial,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul]
  module

theorem apply_high (hd : 0 < d) (a : A.PosSemidef)
    (h : diffApply (K+R) A ≤ P) (e : diffApply R A ≤ d^2 • P) :
    diffApply K A ≤ (1+d)^2 • P := by
  have z := apply_mix (K+R) (-R) a d
  rw [add_neg_cancel_right,show diffApply (-R) A = diffApply R A by
    simp only [diffApply,Pi.neg_apply,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]] at z
  have u := z.trans (add_le_add (smul_le_smul_of_nonneg_left h (by positivity))
    (smul_le_smul_of_nonneg_left e (by positivity)))
  rw [smul_smul,← add_smul,show d*(1+d)+(1+d)*d^2 = d*(1+d)^2 by ring,← smul_smul] at u
  have b := smul_le_smul_of_nonneg_left u (inv_pos.mpr hd).le
  rwa [inv_smul_smul₀ hd.ne',inv_smul_smul₀ hd.ne'] at b

theorem adj_high (hd : 0 < d) (a : A.PosSemidef)
    (h : diffAdj (K+R) A ≤ P) (e : diffAdj R A ≤ d^2 • P) :
    diffAdj K A ≤ (1+d)^2 • P := by
  have k := apply_high (K:=fun j => (K j)ᴴ) (R:=fun j => (R j)ᴴ) (P:=P) hd a
  have f : (fun j => (K j)ᴴ) + (fun j => (R j)ᴴ) = (fun j => ((K+R) j)ᴴ) := by
    funext j
    exact (conjTranspose_add _ _).symm
  rw [f,apply_flip,apply_flip,apply_flip] at k
  exact k h e

theorem scalar_limit (hd : 0 < d) (hu : d ≤ 1/2) (v : 12*d ≤ η) :
    (1-η)*(1+d)^3 ≤ 1-2*d^2 - (1+d)*d := by
  have a : d^2 ≤ d := by nlinarith
  have b : d^3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left a hd.le]
  have c : 1 ≤ (1+d)^3 := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ η by linarith)]

theorem apply_low (hd : 0 < d) (hu : d ≤ 1/2) (v : 12*d ≤ η) (a : A.PosSemidef)
    (h : 1-2*d^2 ≤ (diffApply (K+R) A).trace.re) (e : (diffApply R A).trace.re ≤ d^2) :
    1-η ≤ ((1+d)⁻¹)^2 * (diffApply K A).trace.re := by
  have z := trace_order (apply_mix K R a d)
  simp only [Matrix.trace_smul,Matrix.trace_add,Complex.add_re,Complex.smul_re,smul_eq_mul] at z
  have b := (mul_le_mul_of_nonneg_left h hd.le).trans (z.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+d)) _))
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < d*(1+d) by positivity)
  have j := mul_le_mul_of_nonneg_left (scalar_limit hd hu v) hd.le
  linarith

end PinOrd
#print axioms PinOrd.apply_scaled
#print axioms PinOrd.adj_scaled
#print axioms PinOrd.apply_flip
#print axioms PinOrd.apply_mix
#print axioms PinOrd.apply_high
#print axioms PinOrd.adj_high
#print axioms PinOrd.scalar_limit
#print axioms PinOrd.apply_low
