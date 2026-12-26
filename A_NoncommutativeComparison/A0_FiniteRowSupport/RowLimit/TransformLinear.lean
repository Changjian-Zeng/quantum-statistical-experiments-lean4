import TransformCenter

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

variable [Fintype T] [Nonempty T]

theorem extra_scaled (A : System X) {p : ℝ} (hp : 0 < p) :
    extra (state (weight X p hp) * A) = state (weight X p hp) * extra A := by
  unfold extra
  change _ = state (join (weight _ _ _) (weight _ _ _))
  refine relabel_eq (Equiv.prodUnique Unit Unit).symm fun t _ => ?_
  change level (state (weight X p hp) * A) = p * level A
  simp only [level,total_prod,total_weight,Pi.mul_apply,Finset.mul_sum]

theorem frame_scaled (A : System X) {p : ℝ} (hp : 0 < p) :
    frame (state (weight X p hp) * A) = state (weight X p hp) * frame A := by
  unfold frame
  change _ = state (join (weight _ _ _) (frameTable _))
  refine relabel_eq (Equiv.uniqueProd T Unit).symm fun t i => ?_
  change T at i
  change totalMass (state (weight X p hp) * A) i * axis X t i =
    p * (totalMass A i * axis X t i)
  simp only [total_prod,total_weight,Pi.mul_apply,mul_assoc]

def defect (s : Scale X) (A B : System X) :=
  form s (A*B) - H s A * form s B - H s B * form s A

variable {s : Scale X} (hd : s.d = 0)
include hd

theorem form_scaled (A : System X) {p : ℝ} (hp : 0 < p) :
    form s (state (weight X p hp)*A) = p * form s A := by
  let W := state (weight X p hp)
  have z : integral s W = 0 := by
    rw [integral,V,score_weight s.hf.toNormalized s.hx hp,s.zero,mul_zero]
  rw [form,center,extra_scaled,frame_scaled,← mul_add,integral_product s hd,
    integral_product s hd,z,H_prod,H_scalar,form]
  unfold center
  ring

theorem defect_sum (A B C : System X) : defect s (A+B) C = defect s A C + defect s B C := by
  unfold defect
  rw [add_mul,form_sum hd,form_sum hd,H_sum]
  ring

theorem defect_scaled (A B : System X) {p : ℝ} (hp : 0 < p) :
    defect s (state (weight X p hp)*A) B = p * defect s A B := by
  unfold defect
  rw [mul_assoc,form_scaled hd,form_scaled hd,H_prod,H_scalar]
  ring

theorem defect_weight (A : System X) {p : ℝ} (hp : 0 < p) :
    defect s (state (weight X p hp)) A = 0 := by
  rw [defect,form_scaled hd,H_scalar,form_weight hd]
  ring

theorem defect_balanced {A B : System X} (h : totalMass A = totalMass B) (C : System X) :
    defect s A C = defect s B C := by
  have e : totalMass (A*C) = totalMass (B*C) := by rw [total_prod,total_prod,h]
  have v := form_difference hd e
  rw [integral_product s hd,integral_product s hd,H_balanced hd h] at v
  unfold defect
  rw [H_balanced hd h]
  linarith [congrArg (fun t => H s C * t) (form_difference hd h)]

omit hd in
theorem defect_comm (s : Scale X) (A B : System X) : defect s A B = defect s B A := by
  unfold defect
  rw [mul_comm A B]
  ring

omit hd in
theorem defect_chain (s : Scale X) (A B C : System X) :
    H s C * defect s A B + defect s (A*B) C =
    H s A * defect s B C + defect s A (B*C) := by
  unfold defect
  rw [H_prod,H_prod,mul_assoc]
  ring

end RowTransform

#print axioms RowTransform.extra_scaled
#print axioms RowTransform.frame_scaled
#print axioms RowTransform.defect
#print axioms RowTransform.form_scaled
#print axioms RowTransform.defect_sum
#print axioms RowTransform.defect_scaled
#print axioms RowTransform.defect_weight
#print axioms RowTransform.defect_balanced
#print axioms RowTransform.defect_comm
#print axioms RowTransform.defect_chain
