import QuantumSpectral.SwapBound
import QuantumSpectral.DensityTail

/-! Dimension-independent stability for approximate domination of a density tensor power. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {I : Type} [Fintype I] {A : I → Space m} {C : Space m}
    {w : I → ℝ} {δ : ℝ}

private theorem distance_identity {Z : Space m} (hz : Z.PosSemidef) (hc : C.PosSemidef) :
    sq (Z - C) = sq Z - expectation Z C - expectation Z C + sq C := by
  simp only [sq,expectation,conjTranspose_sub,hz.isHermitian.eq,hc.isHermitian.eq,
    Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [Matrix.trace_mul_comm C Z]
  ring

theorem density_stability_refined (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ i, (A i).trace = 1) (tc : C.trace = 1) (hw : Prior w)
    (hn : 2 ≤ n) (h : (1-δ) • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n) :
    (∑ i, w i * sq (A i - C)) ≤ δ * (1 + sq C) := by
  have pair := density_restrict ta tc h hn
  have purity := swap_nonneg (Matrix.le_iff.mp pair)
  rw [map_sub,map_sum,map_smul,smul_eq_mul,swap_value hc tc,sub_nonneg] at purity
  simp only [map_smul,smul_eq_mul,fun i => swap_value (ha i) (ta i),mul_sub,
    mul_one,Finset.sum_sub_distrib,hw.2] at purity
  have single := density_marginal ta tc h (le_trans (by decide : 1 ≤ 2) hn)
  have cross := expectation_positive (Matrix.le_iff.mp single) hc
  have eq : expectation ((∑ i, w i • A i) - (1-δ) • C) C =
      (∑ i, w i * expectation (A i) C) - (1-δ) * sq C := by
    rw [← expectation_weighted]
    simp only [expectation,Matrix.sub_mul,trace_sub,Complex.sub_re,Matrix.smul_mul,
      trace_smul,Complex.smul_re,smul_eq_mul,sq,hc.isHermitian.eq]
  rw [eq] at cross
  simp only [fun i => distance_identity (ha i) hc,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul]
  linarith only [purity,cross]

theorem density_stability (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ i, (A i).trace = 1) (tc : C.trace = 1) (hw : Prior w)
    (hd : 0 ≤ δ) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n) :
    (∑ i, w i * sq (A i - C)) ≤ 2*δ := by
  refine (density_stability_refined ha hc ta tc hw hn h).trans ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [density_purity hc tc]) hd

end QuantumSpectral
