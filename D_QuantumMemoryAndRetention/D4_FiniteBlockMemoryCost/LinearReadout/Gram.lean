import Gaussian
import PTP

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open QInt

def column : Sq I9 := Matrix.of fun i k => liftG (col i k)
def coeff (i : I9) : ℂ := (wt i : ℂ)
def probe (i : I9) : ℂ := liftG (v i)
def ramp (i : I9) : ℂ := liftG (p i)
def lid : Sq I9 := vecMulVec ramp (star ramp)
def ceiling : Sq I9 := (c:ℂ)⁻¹ • lid

theorem gram_lift (i j : I9) :
    liftG (gram i j) = (column * diagonal coeff * columnᴴ) i j := by
  rw [gram,liftG_sum9,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,liftG_scale,liftG_prod,liftG_bar]
  change (wt k:ℂ) * (column i k * star (column j k)) = column i k * (wt k:ℂ) * star (column j k)
  ring

theorem target_lift (i j : I9) :
    liftG (target i j) = ((q:ℂ) • (lid - (c:ℂ) • HX)) i j := by
  rw [target,liftG_scale,liftG_diff,liftG_scale,liftG_prod,liftG_bar,liftG_hx]
  rfl

theorem gram_identity : (q:ℂ) • (lid - (c:ℂ) • HX) =
    column * diagonal coeff * columnᴴ := by
  ext i j : 1
  rw [← target_lift,← gram_lift]
  exact congrArg liftG (of_decide_eq_true (check9 (check9 gram_ok i) j)).symm

theorem lift_c : (0:ℂ) < c := by exact_mod_cast QInt.cpos

theorem lid_pos : lid.PosSemidef := posSemidef_vecMulVec_self_star ramp

theorem ceiling_pos : ceiling.PosSemidef :=
  lid_pos.smul (inv_nonneg.mpr lift_c.le)

theorem ceiling_dominates : (ceiling - HX).PosSemidef := by
  have h : (diagonal coeff).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ (wt i:ℂ)
    have hp : 0 ≤ wt i := of_decide_eq_true (check9 weights i)
    exact_mod_cast hp
  have hG := h.mul_mul_conjTranspose_same column
  rw [← gram_identity] at hG
  have pos : (0:ℂ) < q := by exact_mod_cast qpos
  have h' := hG.smul (inv_nonneg.mpr pos.le)
  rw [inv_smul_smul₀ pos.ne'] at h'
  have h'' := h'.smul (inv_nonneg.mpr lift_c.le)
  rw [smul_sub,inv_smul_smul₀ lift_c.ne'] at h''
  exact h''

theorem probe_norm : (star probe ⬝ᵥ probe).re = (v2:ℝ) := by
  have h : liftG (sum9 fun i => QInt.prod (bar (v i)) (v i)) = star probe ⬝ᵥ probe := by
    rw [liftG_sum9]
    simp only [liftG_prod,liftG_bar]
    rfl
  rw [← h]
  rfl

theorem probe_eval : (star probe ⬝ᵥ HY.mulVec probe).re = (test:ℝ) := by
  have h : liftG (sum9 fun i => QInt.prod (bar (v i)) (sum9 fun j => QInt.prod (hy i j) (v j))) =
      star probe ⬝ᵥ HY.mulVec probe := by
    simp only [liftG_sum9,liftG_prod,liftG_bar,liftG_hy]
    rfl
  rw [← h]
  rfl

theorem lid_trace : lid.trace.re = (p2:ℝ) := by
  have h : liftG (sum9 fun i => QInt.prod (p i) (bar (p i))) = lid.trace := by
    simp only [liftG_sum9,liftG_prod,liftG_bar]
    rfl
  rw [← h]
  rfl

theorem strict_test : ceiling.trace.re * (star probe ⬝ᵥ probe).re <
    (star probe ⬝ᵥ HY.mulVec probe).re := by
  rw [probe_norm,probe_eval,ceiling,trace_smul,smul_eq_mul]
  have cc : (c:ℂ)⁻¹ = (( (c:ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [cc,Complex.re_ofReal_mul,lid_trace, mul_assoc,inv_mul_lt_iff₀]
  · exact_mod_cast separation
  · exact_mod_cast cpos

theorem no_positive_map :
    ¬ ∃ T : Sq I9 →ₗ[ℂ] Sq I9, PTP T ∧ T XR = YR ∧ T XS = YS :=
  obstruction ceiling_pos ceiling_dominates strict_test

end QCert

#print axioms QCert.column
#print axioms QCert.coeff
#print axioms QCert.probe
#print axioms QCert.ramp
#print axioms QCert.lid
#print axioms QCert.ceiling
#print axioms QCert.gram_lift
#print axioms QCert.target_lift
#print axioms QCert.gram_identity
#print axioms QCert.lift_c
#print axioms QCert.lid_pos
#print axioms QCert.ceiling_pos
#print axioms QCert.ceiling_dominates
#print axioms QCert.probe_norm
#print axioms QCert.probe_eval
#print axioms QCert.lid_trace
#print axioms QCert.strict_test
#print axioms QCert.no_positive_map
