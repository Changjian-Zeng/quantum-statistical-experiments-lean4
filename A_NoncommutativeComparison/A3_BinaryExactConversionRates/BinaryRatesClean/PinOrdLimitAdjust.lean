import PinOrdLimitYoung

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open StateWindow PinnedRates Real
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A P : Sq I} {d : ℝ}

theorem scaled_cap (hd : 0 < d) (h : A ≤ (1+d)^2 • P) :
    ((1+d)⁻¹)^2 • A ≤ P := by
  have x := smul_le_smul_of_nonneg_left h (sq_nonneg (1+d)⁻¹)
  simpa only [inv_pow,inv_smul_smul₀ (show (1+d)^2 ≠ 0 by positivity)] using x

theorem scaled_keep (hd : 0 < d) (h : A ≤ P) (a : A.PosSemidef) :
    ((1+d)⁻¹)^2 • A ≤ P := by
  have b : ((1+d)⁻¹)^2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  exact (smul_le_smul_of_nonneg_right b a.nonneg).trans ((one_smul ℝ A).le.trans h)

theorem unravel_scaled (W : Sq (I × I)) (x : ℝ) :
    unravel (x • W) = x • unravel W := rfl

theorem dressed_scaled (F : Sq I) (W : Sq (I × I)) (x : ℝ) :
    dressed F (x • W) = x • dressed F W := by
  funext i
  simp only [dressed,unravel_scaled,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul]

theorem adjust : StateWindow.Adjust := by
  intro η hη
  let d := min (η/12) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hu : d ≤ 1/2 := min_le_right _ _
  have v : 12*d ≤ η := by linarith [show d ≤ η/12 from min_le_left _ _]
  refine ⟨d^2,by positivity,by nlinarith,?_⟩
  intro I _ _ W R F P σ t k
  refine ⟨(1+d)⁻¹,?_⟩
  rw [dressed_scaled,unravel_scaled,apply_scaled,adj_scaled,apply_scaled,adj_scaled,
    Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  have a : initial F W R = dressed F W + unravel R := rfl
  have b := k.first
  have c := k.total
  have f := k.norm
  rw [a] at b c f
  have z := trace_order k.error
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,k.state.2,Complex.one_re,mul_one] at z
  exact ⟨scaled_cap hd (apply_high hd k.input.1 b k.error),apply_low hd hu v k.input.1 c z,
    scaled_cap hd (adj_high hd Matrix.PosSemidef.one f k.loss),
    scaled_keep hd k.row (diffApply_pos _ Matrix.PosSemidef.one),
    scaled_keep hd k.col (diffAdj_pos _ Matrix.PosSemidef.one)⟩

end PinOrd
#print axioms PinOrd.scaled_cap
#print axioms PinOrd.scaled_keep
#print axioms PinOrd.unravel_scaled
#print axioms PinOrd.dressed_scaled
#print axioms PinOrd.adjust
