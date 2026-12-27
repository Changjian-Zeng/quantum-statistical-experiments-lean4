import LiftFrame
import LiftIntegral

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

variable [Fintype T] [Nonempty T]
variable {A B : System T}

theorem extra_weight {p : ℝ} (hp : 0 < p) :
    extra (state (weight T p hp)) = state (weight T p hp) * extra 1 := by
  simpa only [mul_one] using extra_scaled (1:System T) hp

theorem frame_weight {p : ℝ} (hp : 0 < p) :
    frame (state (weight T p hp)) = state (weight T p hp) * frame 1 := by
  simpa only [mul_one] using frame_scaled (1:System T) hp

def center (s : Scale X) (A : System T) := integral s (A+extra A) - integral s (frame A)

def form (s : Scale X) (A : System T) := center s A - H s A * center s 1

variable {s : Scale X} (hd : s.d = 0)
include hd

theorem center_sum (A B : System T) : center s (A+B) = center s A + center s B := by
  have h := integral_difference s hd (frame_total A).symm (B+extra B)
  have k := integral_difference s hd (frame_total B).symm (frame A)
  rw [add_comm (B+_),add_comm (frame B)] at k
  unfold center
  rw [extra_sum,frame_sum,show A+B+(extra A+extra B) = A+extra A+(B+extra B) by ac_rfl]
  linarith

theorem form_sum (A B : System T) : form s (A+B) = form s A + form s B := by
  unfold form
  rw [center_sum hd,H_sum]
  ring

theorem form_difference (h : totalMass A = totalMass B) :
    form s A - form s B = integral s A - integral s B := by
  unfold form center
  rw [frame_eq h,extra_eq h,H_balanced hd h]
  linarith [integral_difference s hd h (extra B)]

theorem form_weight {p : ℝ} (hp : 0 < p) : form s (state (weight T p hp)) = 0 := by
  let W := state (weight T p hp)
  have z : integral s W = 0 := by
    rw [integral,V,score_weight s.hf hp,s.zero,mul_zero]
  have e : W + W * extra 1 = W * (1+extra 1) := by rw [mul_add,mul_one]
  rw [form,center,extra_weight,frame_weight,e,integral_product s hd,
    integral_product s hd,z,center]
  ring

theorem form_normal (h : totalMass A = 1) : form s A = V s A := by
  have e := form_difference hd (h.trans (total_one T).symm)
  have k : form s 1 = 0 := by simpa only [weight_one] using form_weight hd zero_lt_one
  rw [k,sub_zero,integral,integral,val_one,H_normal s h,J,hd] at e
  simpa using e

theorem form_mono (h : reaches A B) : form s A ≤ form s B := by
  have e := reaches_total h
  rw [← sub_nonpos,form_difference hd e,integral,integral,H_balanced hd e,sub_nonpos]
  exact mul_le_mul_of_nonneg_left (val_mono s h) (H_pos s B).le

end PacketSystems.Lift
