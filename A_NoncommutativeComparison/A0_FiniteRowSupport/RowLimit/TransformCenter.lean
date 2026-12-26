import TransformFrame
import TransformIntegral

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

variable [Fintype T] [Nonempty T]
variable {A B : System X}

theorem frame_eq (h : totalMass A = totalMass B) : frame A = frame B :=
  relabel_eq (Equiv.refl T) fun t i => congrArg (· * axis X t i) (congrFun h i)

theorem extra_eq (h : totalMass A = totalMass B) : extra A = extra B := by
  unfold extra
  refine relabel_eq (Equiv.refl Unit) fun t _ => ?_
  change level A = level B
  simp only [level,h]

theorem extra_weight {p : ℝ} (hp : 0 < p) :
    extra (state (weight X p hp)) = state (weight X p hp) * extra 1 := by
  unfold extra
  change _ = state (join (weight _ _ _) (weight _ _ _))
  refine relabel_eq (Equiv.prodUnique Unit Unit).symm fun t _ => ?_
  change level (state (weight X p hp)) = p * level (1 : System X)
  simp only [level,total_weight,total_one,Finset.mul_sum,Pi.one_apply,mul_one]

theorem frame_weight {p : ℝ} (hp : 0 < p) :
    frame (state (weight X p hp)) = state (weight X p hp) * frame 1 := by
  unfold frame
  change _ = state (join (weight _ _ _) (frameTable _))
  refine relabel_eq (Equiv.uniqueProd T Unit).symm fun t i => ?_
  change T at i
  change totalMass (state (weight X p hp)) i * axis X t i =
    p * (totalMass (1 : System X) i * axis X t i)
  simp only [total_weight,total_one,Pi.one_apply,one_mul]

def center (s : Scale X) (A : System X) := integral s (A+extra A) - integral s (frame A)

def form (s : Scale X) (A : System X) := center s A - H s A * center s 1

variable {s : Scale X} (hd : s.d = 0)
include hd

theorem center_sum (A B : System X) : center s (A+B) = center s A + center s B := by
  have h := integral_difference s hd (frame_total A).symm (B+extra B)
  have k := integral_difference s hd (frame_total B).symm (frame A)
  rw [add_comm (B+_),add_comm (frame B)] at k
  unfold center
  rw [extra_sum,frame_sum,show A+B+(extra A+extra B) = A+extra A+(B+extra B) by ac_rfl]
  linarith

theorem form_sum (A B : System X) : form s (A+B) = form s A + form s B := by
  unfold form
  rw [center_sum hd,H_sum]
  ring

theorem form_difference (h : totalMass A = totalMass B) :
    form s A - form s B = integral s A - integral s B := by
  unfold form center
  rw [frame_eq h,extra_eq h,H_balanced hd h]
  linarith [integral_difference s hd h (extra B)]

theorem form_weight {p : ℝ} (hp : 0 < p) : form s (state (weight X p hp)) = 0 := by
  let W := state (weight X p hp)
  have z : integral s W = 0 := by
    rw [integral,V,score_weight s.hf.toNormalized s.hx hp,s.zero,mul_zero]
  have e : W + W * extra 1 = W * (1+extra 1) := by rw [mul_add,mul_one]
  rw [form,center,extra_weight,frame_weight,e,integral_product s hd,
    integral_product s hd,z,center]
  ring

theorem form_normal (h : totalMass A = 1) : form s A = V s A := by
  have e := form_difference hd (h.trans (total_one X).symm)
  have k : form s 1 = 0 := form_weight hd zero_lt_one
  rw [k,sub_zero,integral,integral,val_one,H_normal s h,J,hd] at e
  simpa using e

theorem form_mono (h : reaches A B) : form s A ≤ form s B := by
  have e : totalMass A = totalMass B := by
    revert h
    exact Quotient.inductionOn₂ A B fun _ _ h => funext (mass_eq h)
  rw [← sub_nonpos,form_difference hd e,integral,integral,H_balanced hd e,sub_nonpos]
  exact mul_le_mul_of_nonneg_left (val_mono s h) (H_pos s B).le

end RowTransform

#print axioms RowTransform.frame_eq
#print axioms RowTransform.extra_eq
#print axioms RowTransform.extra_weight
#print axioms RowTransform.frame_weight
#print axioms RowTransform.center
#print axioms RowTransform.form
#print axioms RowTransform.center_sum
#print axioms RowTransform.form_sum
#print axioms RowTransform.form_difference
#print axioms RowTransform.form_weight
#print axioms RowTransform.form_normal
#print axioms RowTransform.form_mono
