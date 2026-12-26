import QuantumSpectral.DominanceOrder

/-! The antisymmetric two-copy observable controls the average purity. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

private def pairIdx (i j : Fin m) : Fin (m^2) := (tupleEquivPow m 2).symm ![i,j]

private def gap (D : Space (m^2)) (i j : Fin m) : ℝ :=
  (D (pairIdx i j) (pairIdx i j)).re - (D (pairIdx i j) (pairIdx j i)).re

def swapGap (m : ℕ) : Space (m^2) →ₗ[ℝ] ℝ where
  toFun D := ∑ i, ∑ j, gap D i j
  map_add' := by
    intro D E
    simp only [gap,Matrix.add_apply,Complex.add_re,add_sub_add_comm,Finset.sum_add_distrib]
  map_smul' := by
    intro c D
    simp only [gap,Matrix.smul_apply,Complex.smul_re,RingHom.id_apply,smul_sub,Finset.smul_sum]

theorem swap_nonneg {D : Space (m^2)} (hd : D.PosSemidef) : 0 ≤ swapGap m D := by
  have pairs (i j : Fin m) : 0 ≤ gap D i j + gap D j i := by
    have v := (Complex.nonneg_iff.mp (hd.dotProduct_mulVec_nonneg
      (Pi.single (pairIdx i j) 1 - Pi.single (pairIdx j i) 1))).1
    simp only [star_sub,Pi.star_single,star_one,Matrix.mulVec_sub,Matrix.mulVec_single_one,
      sub_dotProduct,single_dotProduct,one_mul,Pi.sub_apply,Matrix.col_apply,Complex.sub_re] at v
    unfold gap
    linarith only [v]
  have sum : 0 ≤ ∑ i, ∑ j, (gap D i j + gap D j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pairs i j
  simp only [Finset.sum_add_distrib] at sum
  rw [Finset.sum_comm (f := fun i j => gap D j i)] at sum
  change 0 ≤ ∑ i, ∑ j, gap D i j
  linarith only [sum]

theorem swap_value {Z : Space m} (hz : Z.PosSemidef) (tr : Z.trace = 1) :
    swapGap m (matTensorPow Z 2) = 1 - sq Z := by
  have prod : (∑ i, ∑ j, (Z i i * Z j j).re) = 1 := by
    have h : (Z.trace * Z.trace).re = 1 := by rw [tr,one_mul,Complex.one_re]
    rw [Finset.sum_comm]
    simpa only [trace,diag_apply,Finset.sum_mul,Finset.mul_sum,Complex.re_sum] using h
  change (∑ i, ∑ j, gap (matTensorPow Z 2) i j) = _
  simp only [gap,pairIdx,matTensorPow_apply_tuple,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Finset.sum_sub_distrib,sq,hz.isHermitian.eq]
  rw [prod]
  simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum]

theorem density_purity {Z : Space m} (hz : Z.PosSemidef) (tr : Z.trace = 1) : sq Z ≤ 1 :=
  sub_nonneg.mp ((swap_value hz tr) ▸ swap_nonneg (tensor_positive hz 2))

end QuantumSpectral
