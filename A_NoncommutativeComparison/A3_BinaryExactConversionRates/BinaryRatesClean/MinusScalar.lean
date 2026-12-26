import FormBase
import OrdinaryLaw
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

theorem root_line (x : ℝ) : CFC.sqrt (exp x • (1:Sq D)) =
    exp (x / 2) • (1:Sq D) := by
  have h : (exp (x/2) • (1:Sq D)).PosDef := Matrix.PosDef.one.smul (exp_pos _)
  have e : (exp (x/2) • (1:Sq D))^2 = exp x • (1:Sq D) := by
    rw [sq,smul_mul_assoc,Matrix.one_mul,smul_smul,← exp_add,add_halves]
  rw [← e,CFC.sqrt_sq _ h.posSemidef.nonneg]

theorem inv_line (x : ℝ) : (exp x • (1:Sq D))⁻¹ = exp (-x) • (1:Sq D) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,Matrix.one_mul,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]

variable [Fintype L] [DecidableEq L]

def minusLog (b : L) (w x : L → ℝ) (i : L) : ℝ :=
  if i = b then -x b / w b else (x i - x b) / w i

omit [Fintype L] in
theorem minus_line (hw : OpenPowers w) (b : L) (x : L → ℝ) :
    factors b (scalarInput x) = lineTest w (minusLog b w x) := by
  let A : L → Sq Unit := fun i => exp (x i) • (1:Sq Unit)
  have e : formAt b A = fun i => exp (-w i * minusLog b w x i / 2) • (1:Sq Unit) := by
    funext i
    by_cases h : i = b
    · subst i
      rw [form_at_base,minusLog,ite_eq_left rfl,neg_mul,mul_div_cancel₀ _ (hw b).2.2,neg_neg]
      exact root_line _
    rw [form_at_other b _ h,minusLog,ite_eq_right h,neg_mul,mul_div_cancel₀ _ (hw i).2.2]
    dsimp only [A]
    rw [root_line,inv_line,smul_mul_assoc,Matrix.one_mul,smul_smul,smul_mul_assoc,
      Matrix.one_mul,smul_smul,← exp_add,← exp_add,root_line]
    congr 2
    ring
  unfold factors lineTest shiftBy
  congr 1

theorem minus_value (hw : OpenPowers w) (r : Reading w f) (b : L) (x : L → ℝ) :
    f (factors b (scalarInput x)) = exp (∑ i, x i * negCoeff b w (coeff w f) i) := by
  rw [minus_line hw, line_formula hw r]
  congr 1
  let p := coeff w f
  have e : ∑ i ∈ Finset.univ.erase b, minusLog b w x i * p i =
      ∑ i ∈ Finset.univ.erase b, (x i - x b) * (p i / w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [minusLog,ite_eq_right (Finset.ne_of_mem_erase hi)]
    ring
  have n := neg_identity b w p x
  rw [← Finset.sum_erase_add _ (fun i => (x i - x b) * (p i / w i)) (Finset.mem_univ b)] at n
  change ∑ i, minusLog b w x i * p i = ∑ i, x i * negCoeff b w p i
  rw [← Finset.sum_erase_add _ (fun i => minusLog b w x i * p i) (Finset.mem_univ b),
    e,minusLog,ite_eq_left rfl]
  linear_combination n

end CongruentForms
#print axioms CongruentForms.root_line
#print axioms CongruentForms.inv_line
#print axioms CongruentForms.minusLog
#print axioms CongruentForms.minus_line
#print axioms CongruentForms.minus_value
