import TransformLinear

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

variable [Fintype T] [Nonempty T]

omit [Fintype T] [Nonempty T] in
theorem axis_identity (B : System X) (i : T) :
    let W := state (weight X (totalMass B i) (total_pos B i))
    totalMass (B * marker X i + (W+W)) = totalMass ((B+B) + W * marker X i) := by
  dsimp only
  simp only [total_sum,total_prod,total_weight]
  funext j
  simp only [Pi.add_apply,Pi.mul_apply,total_marker]
  split
  next e => rw [total_equal B j i e]; ring
  ring

def derivative (s : Scale X) (i : T) (A : System X) := form s A - defect s A (marker X i)

variable {s : Scale X} (hd : s.d = 0) {i : T}

include hd

theorem defect_mark (hi : ∀ A, H s A = totalMass A i) (A B : System X) :
    defect s (A*B) (marker X i) =
      H s A * defect s B (marker X i) + H s B * defect s A (marker X i) + defect s A B := by
  have e := defect_balanced hd (axis_identity B i) A
  rw [defect_sum hd,defect_sum hd,defect_weight hd,defect_sum hd,
    defect_sum hd,defect_scaled hd] at e
  have k := defect_chain s A B (marker X i)
  have m : H s (marker X i) = 1 := by rw [hi,total_marker,ite_eq_left rfl]
  rw [m,defect_comm s A (B*_)] at k
  rw [defect_comm s B A,defect_comm s (marker _ _) A,← hi B] at e
  linarith

theorem derivative_sum (i : T) (A B : System X) :
    derivative s i (A+B) = derivative s i A + derivative s i B := by
  unfold derivative
  rw [form_sum hd,defect_sum hd]
  ring

theorem derivative_prod (hi : ∀ A, H s A = totalMass A i) (A B : System X) :
    derivative s i (A*B) = totalMass A i * derivative s i B +
      totalMass B i * derivative s i A := by
  unfold derivative
  rw [defect_mark hd hi,← hi,← hi]
  unfold defect
  ring

theorem derivative_mono (i : T) {A B : System X} (h : reaches A B) :
    derivative s i A ≤ derivative s i B := by
  have e : totalMass A = totalMass B := by
    revert h
    exact Quotient.inductionOn₂ A B fun _ _ h => funext (mass_eq h)
  unfold derivative
  rw [defect_balanced hd e]
  exact sub_le_sub (form_mono hd h) le_rfl

theorem derivative_weight (i : T) {p : ℝ} (hp : 0 < p) :
    derivative s i (state (weight X p hp)) = 0 := by
  rw [derivative,form_weight hd,defect_weight hd,sub_zero]

theorem derivative_normal (i : T) (A : Laws X) :
    derivative s i (record A) = s.p (s.f A.val) := by
  have e := (total_lift A).trans (total_weight X zero_lt_one).symm
  rw [derivative,defect_balanced hd e,defect_weight hd,sub_zero,form_normal hd (total_lift A),
    V,score_record s.hf.toNormalized]

end RowTransform

#print axioms RowTransform.axis_identity
#print axioms RowTransform.derivative
#print axioms RowTransform.defect_mark
#print axioms RowTransform.derivative_sum
#print axioms RowTransform.derivative_prod
#print axioms RowTransform.derivative_mono
#print axioms RowTransform.derivative_weight
#print axioms RowTransform.derivative_normal
