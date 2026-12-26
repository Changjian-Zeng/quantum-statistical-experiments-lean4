import TransformPivot

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}
variable [Fintype T] (s : Scale X)

theorem influence_ratio (A B : System X) :
    influence s A B * H s B = influence s B A * H s A := by
  have e : influence s A B * influence s B (A+1) =
      influence s B A * influence s A (B+1) := by
    rw [← influence_prod,← influence_prod,mul_comm B A]
    congr 1
    simp only [mul_add,mul_one]
    ac_rfl
  rw [add_comm A 1,add_comm B 1,H_swap,H_swap,add_comm B A,← mul_assoc,← mul_assoc] at e
  exact mul_right_cancel₀ (influence_strict s _ _).ne' e

theorem influence_total (hd : s.d = 0) (A B : System X) :
    influence s A B * H s (A+B) = H s A := by
  have e := influence_pair s A B
  rw [J,hd,zero_mul,add_zero] at e
  rw [H_sum,mul_add,influence_ratio,← add_mul,e,one_mul]

def integral (A : System X) := H s A * V s A

theorem integral_product (hd : s.d = 0) (A B : System X) :
    integral s (A*B) = H s B * integral s A + H s A * integral s B := by
  unfold integral
  rw [H_prod,val_prod,hd]
  ring

theorem integral_shift (hd : s.d = 0) (A B : System X)
    {Z W : System X} (h : totalMass Z = totalMass W) :
    integral s (A*Z+B*W) - integral s (A*W+B*W) = H s A * (integral s Z - integral s W) := by
  have e := H_balanced hd (A := A*Z+B*W) (B := A*W+B*W)
    (by rw [total_sum,total_sum,total_prod,total_prod A W,h])
  unfold integral
  rw [e,← mul_sub,balanced s A B h,H_balanced hd h,← mul_sub,← add_mul,H_prod]
  have k := influence_total s hd A B
  linear_combination (H s W * (V s Z - V s W)) * k

theorem integral_difference (hd : s.d = 0) {A B : System X}
    (h : totalMass A = totalMass B) (C : System X) :
    integral s (A+C) - integral s (B+C) = integral s A - integral s B := by
  have t : totalMass (C*inverse B*B) = totalMass C := by
    rw [total_prod,total_prod,inverse,total_ray]
    funext i
    simp only [Pi.mul_apply,mul_assoc,inv_mul_cancel₀ (total_pos B i).ne',mul_one]
  have e := integral_shift s hd 1 (C*inverse B) h
  rw [one_mul,one_mul,H_one,one_mul] at e
  rw [← e]
  have q := val_exchange s h t.symm
  have es : H s (A+C) = H s (B+C) := H_balanced hd (by rw [total_sum,total_sum,h])
  have u := H_balanced hd (A := A+(C*inverse B*B)) (B := B+C)
    (by rw [total_sum,total_sum,h,t])
  have v := H_balanced hd (A := B+(C*inverse B*B)) (B := B+C)
    (by rw [total_sum,total_sum,t])
  unfold integral
  rw [es,u,v,← mul_sub,← mul_sub,q]

end RowTransform

#print axioms RowTransform.influence_ratio
#print axioms RowTransform.influence_total
#print axioms RowTransform.integral
#print axioms RowTransform.integral_product
#print axioms RowTransform.integral_shift
#print axioms RowTransform.integral_difference
