import LiftParts
import PacketBlend

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

theorem total_weight (T : Type) {p : ℝ} (hp : 0 < p) :
    totalMass (state (weight T p hp)) = fun _ => p := total_ray _ (fun _ => hp)

theorem density_eq {A : System T} {p : ℝ} (hp : 0 < p)
    (h : totalMass A = fun _ => p) : density A = state (weight T p hp) :=
  ray_eq (ht := fun _ => hp) h

theorem sum_record {A B : System T} {p : ℝ} (hp : p ∈ MixtureScale.J)
    (ha : totalMass A = fun _ => p) (hb : totalMass B = fun _ => 1-p) :
    A+B = mass (blend p (rep B) (rep A)) := by
  rw [mass_blend hp,← density_eq _ hb,← density_eq _ ha,rescale,rescale,add_comm]

variable {f : States T → ℝ} (hf : Stable X f)
include hf

theorem score_weight {p : ℝ} (hp : 0 < p) : score f (state (weight T p hp)) = 0 :=
  ray_zero hf (fun _ => p) (fun _ => hp)

theorem score_flag {A B : System T} (h : totalMass A = totalMass B)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    score f (state (weight T (1-p) (sub_pos.mpr hq)) * A + state (weight T p hp) * B) =
      f (blend p (rep A) (rep B)) := by
  let K := state (weight T (1-p) (sub_pos.mpr hq))
  let L := state (weight T p hp)
  have eq : inverse A * (K*A+L*B) = mass (blend p (rep A) (rep B)) := by
    rw [mul_add,mul_left_comm (inverse A) K,mul_left_comm (inverse A) L,
      rep_record,inverse_eq h,rep_record,mass_blend ⟨hp,hq⟩]
  have a := congrArg (score f) eq
  rw [score_prod hf,score_record hf] at a
  have v : score f (inverse A) = 0 := ray_zero hf _ _
  rwa [v,zero_add] at a

theorem score_half {A B : System T} (h : totalMass A = totalMass B) :
    score f (A+B) = f (blend (1/2) (rep A) (rep B)) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hq : (1/2:ℝ) < 1 := by norm_num
  have e := score_flag hf h hp hq
  have z : state (weight T (1-1/2) (sub_pos.mpr hq)) = state (weight T (1/2) hp) :=
    ray_eq (hs := fun _ => sub_pos.mpr hq) (ht := fun _ => hp) (funext fun _ => by norm_num)
  rw [z,← mul_add,score_prod hf,score_weight hf,zero_add] at e
  exact e

theorem peak_sum (hp : PeakRule f) {A B : System T} (h : totalMass A = totalMass B) :
    score f (A+B) = max (score f A) (score f B) := by
  rw [score_half hf h]
  exact hp _ ⟨by norm_num,by norm_num⟩ _ _

end PacketSystems.Lift
