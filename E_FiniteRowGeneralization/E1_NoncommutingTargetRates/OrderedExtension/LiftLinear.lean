import LiftCenter

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

variable [Fintype T] [Nonempty T]

def defect (s : Scale X) (A B : System T) :=
  form s (A*B) - H s A * form s B - H s B * form s A

variable {s : Scale X} (hd : s.d = 0)
include hd

theorem form_scaled (A : System T) {p : ℝ} (hp : 0 < p) :
    form s (state (weight T p hp)*A) = p * form s A := by
  let W := state (weight T p hp)
  have z : integral s W = 0 := by
    rw [integral,V,score_weight s.hf hp,s.zero,mul_zero]
  rw [form,center,extra_scaled,frame_scaled,← mul_add,integral_product s hd,
    integral_product s hd,z,H_prod,H_scalar,form]
  unfold center
  ring

theorem defect_sum (A B C : System T) : defect s (A+B) C = defect s A C + defect s B C := by
  unfold defect
  rw [add_mul,form_sum hd,form_sum hd,H_sum]
  ring

theorem defect_scaled (A B : System T) {p : ℝ} (hp : 0 < p) :
    defect s (state (weight T p hp)*A) B = p * defect s A B := by
  unfold defect
  rw [mul_assoc,form_scaled hd,form_scaled hd,H_prod,H_scalar]
  ring

theorem defect_weight (A : System T) {p : ℝ} (hp : 0 < p) :
    defect s (state (weight T p hp)) A = 0 := by
  rw [defect,form_scaled hd,H_scalar,form_weight hd]
  ring

theorem defect_balanced {A B : System T} (h : totalMass A = totalMass B) (C : System T) :
    defect s A C = defect s B C := by
  have e : totalMass (A*C) = totalMass (B*C) := by rw [total_prod,total_prod,h]
  have v := form_difference hd e
  rw [integral_product s hd,integral_product s hd,H_balanced hd h] at v
  unfold defect
  rw [H_balanced hd h]
  linarith [congrArg (fun t => H s C * t) (form_difference hd h)]

omit hd in
theorem defect_comm (s : Scale X) (A B : System T) : defect s A B = defect s B A := by
  unfold defect
  rw [mul_comm A B]
  ring

omit hd in
theorem defect_chain (s : Scale X) (A B C : System T) :
    H s C * defect s A B + defect s (A*B) C =
    H s A * defect s B C + defect s A (B*C) := by
  unfold defect
  rw [H_prod,H_prod,mul_assoc]
  ring

end PacketSystems.Lift
