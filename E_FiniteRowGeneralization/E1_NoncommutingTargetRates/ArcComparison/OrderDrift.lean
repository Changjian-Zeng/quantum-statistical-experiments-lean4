import OrderSigns
import AnchorCharacterShift

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 250000

variable {L I : Type} [Fintype I] [DecidableEq I] {b : L} {D : Packet L → ℝ}

def rowTrace (b : L) (P : Packet L) := (P.val b).trace.re

/-- The scalar mass component has been removed. -/
structure Tangent (b : L) (D : Packet L → ℝ) : Prop where
  add : ∀ X Y, D (X.sum Y) = D X + D Y
  mul : ∀ X Y, D (X.prod Y) = rowTrace b X * D Y + rowTrace b Y * D X
  mono : Backward D
  common : ∀ t, D (scalarInput (fun _ => t)) = 0

theorem Tangent.scale (r : Tangent b D) {X : L → Sq I} (hx : ∀ i, (X i).PosDef)
    (x : L → ℝ) :
    D (packetOf (fun i => exp (x i) • X i) (fun i => (hx i).smul (exp_pos _))) =
      exp (x b) * D (packetOf X hx) + (X b).trace.re * D (scalarInput x) := by
  have e : D (packetOf (fun i => exp (x i) • X i) (fun i => (hx i).smul (exp_pos _))) = D ((scalarInput x).prod (packetOf X hx)) := by
    let e := Equiv.punitProd I
    refine unitary_value (.inr r.mono) _ _ (permute e) (permute_iso e) (permute_coiso e)
      (fun i => ?_)
    change permute e * (exp (x i) • X i) =
      ((exp (x i) • (1:Sq Unit)) ⊗ₖ X i) * permute e
    have aeq : (exp (x i) • (1:Sq Unit)) ⊗ₖ X i =
        permute e * (exp (x i) • X i) * (permute e)ᴴ := by
      rw [permute_sandwich,smul_kronecker]
      ext ⟨u,j⟩ ⟨v,k⟩ : 1
      rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
        Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
      rfl
    rw [aeq,Matrix.mul_assoc _ (permute e)ᴴ,permute_iso,Matrix.mul_one]
  rw [e,r.mul]
  have a : rowTrace b (scalarInput x) = exp (x b) := by
    change (exp (x b) • (1:Sq Unit)).trace.re = _
    rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,trace_one,Complex.natCast_re]
    simp
  rw [a]
  rfl

theorem Tangent.uniform (r : Tangent b D) {X : L → Sq I} (hx : ∀ i, (X i).PosDef)
    {t : ℝ} (ht : 0 < t) :
    D (packetOf (fun i => t • X i) (fun i => (hx i).smul ht)) = t * D (packetOf X hx) := by
  have h := r.scale hx (fun _ => log t)
  rw [r.common,mul_zero,add_zero] at h
  have q : packetOf (fun i => exp (log t) • X i) (fun i => (hx i).smul (exp_pos _)) =
      packetOf (fun i => t • X i) (fun i => (hx i).smul ht) := by
    unfold packetOf
    congr 1
    simp only [exp_log ht]
  rw [q,exp_log ht] at h
  exact h

theorem Tangent.plus (r : Tangent b D) (x y : L → ℝ) :
    D (scalarInput (x+y)) = exp (x b) * D (scalarInput y) + exp (y b) * D (scalarInput x) := by
  have h := r.scale (scalarInput y).hp x
  have e : formScale x (scalarInput y) = scalarInput (x+y) := by
    unfold formScale scalarInput packetOf
    congr 1
    funext i
    rw [Pi.add_apply,exp_add,smul_smul]
  have a : ((scalarInput y).val b).trace.re = exp (y b) := by
    change (exp (y b) • (1:Sq Unit)).trace.re = _
    rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,trace_one,Complex.natCast_re]
    simp
  rw [← e,← a]
  exact h

theorem exp_average {x : ℝ} (hx : 0 ≤ x) :
    ∃ y : ℝ, exp y + exp (-y) = 2 * exp x := by
  let z := √(exp x ^ 2 - 1)
  have he := Real.one_le_exp_iff.mpr hx
  have hz : z^2 = exp x^2 - 1 := Real.sq_sqrt (by nlinarith)
  have hp := add_pos_of_pos_of_nonneg (exp_pos x) (show 0 ≤ z from sqrt_nonneg _)
  refine ⟨log (exp x+z),?_⟩
  rw [exp_neg,exp_log hp,← one_div]
  field_simp
  nlinarith

theorem Tangent.sign (r : Tangent b D) (x : L → ℝ) (e : x b = 0) (p : ∀ i, 0 ≤ x i) :
    D (scalarInput x) ≤ 0 := by
  choose y hy using fun i => exp_average (p i)
  have yb : y b = 0 := by
    have h := hy b
    rw [e,exp_zero,exp_neg,← one_div] at h
    have hp := exp_pos (y b)
    field_simp at h
    apply Real.exp_injective
    rw [exp_zero]
    nlinarith only [h]
  have a := r.plus y (-y)
  rw [add_neg_cancel,Pi.neg_apply,yb,neg_zero,exp_zero,one_mul,one_mul,add_comm] at a
  have u : D (scalarInput (0:L → ℝ)) = 0 := r.common 0
  rw [u] at a
  let v := fun (z : L → ℝ) i => exp (z i) • (1:Sq Unit)
  have pd (z : L → ℝ) (i : L) : (v z i).PosDef := Matrix.PosDef.one.smul (exp_pos _)
  have h := fold_step (pd y) (pd (-y))
    (fun i => (pd x i).smul (_root_.two_pos (α := ℝ))) (fun i => by
      change exp (y i) • (1:Sq Unit) + exp (-y i) • (1:Sq Unit) =
        (2:ℝ) • exp (x i) • (1:Sq Unit)
      rw [← add_smul,hy,smul_smul])
  have k := r.mono _ _ h
  rw [r.add] at k
  have g : 2 * D (scalarInput x) ≤ D (scalarInput y) + D (scalarInput (-y)) :=
    (r.uniform (pd x) (_root_.two_pos (α := ℝ))).symm.trans_le k
  linarith only [g,a]

end OrderFamily
