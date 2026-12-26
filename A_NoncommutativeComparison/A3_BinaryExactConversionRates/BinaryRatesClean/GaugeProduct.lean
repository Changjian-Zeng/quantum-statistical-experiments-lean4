import JointAux
import ChartTensor

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {H : Sq D} {R : Sq J} {s : ℝ}

theorem product_family {P : D → Sq D} {Q : J → Sq J}
    (hp : ProjectionFamily P) (hq : ProjectionFamily Q) :
    ProjectionFamily (fun ij : D × J => P ij.1 ⊗ₖ Q ij.2) := by
  refine ⟨fun ij => ?_,fun ij => ?_,?_,?_⟩
  · rw [conjTranspose_kronecker,hp.herm,hq.herm]
  · rw [← mul_kronecker_mul,hp.idem,hq.idem]
  · intro ij kl ne
    rw [← mul_kronecker_mul]
    by_cases h : ij.1 = kl.1
    · rw [hq.orth _ _ (fun e => ne (Prod.ext h e)), kronecker_zero]
    · rw [hp.orth _ _ h, zero_kronecker]
  · rw [Fintype.sum_prod_type,← one_kronecker_one,← hp.total,← hq.total]
    ext ⟨x,y⟩ ⟨z,w⟩ : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]

omit [DecidableEq D] [DecidableEq J] in
theorem product_eval (P : D → Sq D) (Q : J → Sq J) (x : D → ℝ) (y : J → ℝ) :
    binEval P x ⊗ₖ binEval Q y =
      binEval (fun ij : D × J => P ij.1 ⊗ₖ Q ij.2) (fun ij => x ij.1 * y ij.2) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [binEval, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply,
    kroneckerMap_apply, ← Complex.coe_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gauge_tensor (hh : H.PosSemidef) (hr : R.PosSemidef) (_hu : s < 1) :
    gauge s (H ⊗ₖ R) = gauge s H * gauge s R := by
  obtain ⟨P,x,hp,tp,hx,ex⟩ := unit_spectrum hh
  obtain ⟨Q,y,hq,tq,hy,ey⟩ := unit_spectrum hr
  have tr (ij : D × J) : (P ij.1 ⊗ₖ Q ij.2).trace.re = 1 := by
    have im := (Complex.nonneg_iff.mp
      (atAngle_proj_pos (hp.herm ij.1) (hp.idem ij.1)).trace_nonneg).2
    rw [trace_kronecker,Complex.mul_re,tp,tq,← im,zero_mul,sub_zero,one_mul]
  rw [← ex, ← ey, product_eval, gauge_eval hp tp hx, gauge_eval hq tq hy,
    gauge_eval (product_family hp hq) tr (fun ij => mul_nonneg (hx ij.1) (hy ij.2))]
  unfold momentSize
  rw [← Real.mul_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _)
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _), Fintype.sum_prod_type,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Real.mul_rpow (hx i) (hy j)

theorem gauge_strict [Nonempty J] (hr : R.PosDef) (_hu : s < 1) : 0 < gauge s R := by
  obtain ⟨Q,y,_,hq,tq,hy,_,ey,_⟩ := joint_spectrum hr hr.posSemidef rfl
  rw [← ey,gauge_eval hq tq (fun j => (hy j).le),momentSize]
  exact Real.rpow_pos_of_pos (Finset.sum_pos
    (fun j _ => Real.rpow_pos_of_pos (hy j) _) Finset.univ_nonempty) _

end AnchorLift
#print axioms AnchorLift.product_family
#print axioms AnchorLift.product_eval
#print axioms AnchorLift.gauge_tensor
#print axioms AnchorLift.gauge_strict
