import PinTableProduct

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

theorem pure_action (h : F.IsHermitian) (x : I → ℂ) :
    F * vecMulVec x (star x) * F = vecMulVec (F *ᵥ x) (star (F *ᵥ x)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,h.eq]

theorem small_test (h : F.IsHermitian) (p : A.PosSemidef) (q : B.PosSemidef)
    (e : ∀ x y : I → ℂ, (star x ⬝ᵥ x).re = 1 → (star y ⬝ᵥ y).re = 1 →
      let u := fun a : I × I => (F *ᵥ x) a.1 * conj ((F *ᵥ y) a.2)
      (star u ⬝ᵥ U *ᵥ u).re ≤ c) :
    test (tile F F * U * tile F F) A B ≤ c * A.trace.re * B.trace.re := by
  apply test_product_bound p q
  intro x y hx hy
  rw [test_conj,pure_action h,pure_action h,test_pure]
  exact e x y hx hy

theorem small_output (hp : B.PosSemidef) (hc : 0 ≤ c)
    (u : ∀ A : Sq I, A.PosSemidef → test (U*Uᴴ) A B ≤ c * A.trace.re) :
    diffApply (unravel U) B ≤ c • (1:Sq I) := by
  apply trace_order (diffApply_pos _ hp).isHermitian (Matrix.PosSemidef.one.smul hc).isHermitian
  intro A ha
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,← test_apply]
  exact u A ha

theorem small_input (hp : A.PosSemidef) (hc : 0 ≤ c)
    (u : ∀ B : Sq I, B.PosSemidef → test (U*Uᴴ) A B ≤ c * B.trace.re) :
    diffAdj (unravel U) A ≤ c • (1:Sq I) := by
  apply trace_order (diffAdj_pos _ hp).isHermitian (Matrix.PosSemidef.one.smul hc).isHermitian
  intro B hb
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,← test_adjoint]
  exact u B hb

end StateWindow
#print axioms StateWindow.pure_action
#print axioms StateWindow.small_test
#print axioms StateWindow.small_output
#print axioms StateWindow.small_input
