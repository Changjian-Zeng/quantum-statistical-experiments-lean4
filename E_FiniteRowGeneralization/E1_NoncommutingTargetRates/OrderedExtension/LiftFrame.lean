import LiftPivot

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

open RowCompare (Layer layer_plus layer_times)
open RowCompare.Layer (block)

def layerMass : Layer (System T) →+ (T → ℝ) where
  toFun := fun a => match a with | .nil => 0 | .block x => totalMass x
  map_zero' := rfl
  map_add' := by
    intro a b
    cases a <;> cases b
    · exact (zero_add (0:T → ℝ)).symm
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    · exact total_sum _ _

theorem mass_block (A : System T) : layerMass (block A) = totalMass A := rfl

theorem weight_congr {a b : ℝ} {ha : 0 < a} {hb : 0 < b} (e : a = b) :
    state (weight T a ha) = state (weight T b hb) := by subst b; rfl

variable [Fintype T]

def level (A : System T) : ℝ := ∑ i, totalMass A i

def frameSum (A : System T) : Layer (System T) :=
  ∑ i, block (state (weight T (totalMass A i) (total_pos A i)) * peak i)

theorem frame_value (A : System T) (j : T) : layerMass (frameSum A) j = totalMass A j + level A := by
  simp only [frameSum,map_sum,mass_block,Finset.sum_apply,total_prod,total_weight,Pi.mul_apply,total_peak]
  have q (i : T) : totalMass A i * (if j = i then 2 else 1) =
      (if i = j then totalMass A i else 0) + totalMass A i := by
    by_cases e : i = j
    · rw [e]; simp; ring
    simp [e,Ne.symm e]
  simp_rw [q]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  rfl

theorem frame_add (A B : System T) : frameSum (A+B) = frameSum A + frameSum B := by
  rw [frameSum,frameSum,frameSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← layer_plus,← add_mul,← scalar_sum]
  congr 2
  apply weight_congr
  rw [total_sum,Pi.add_apply]

theorem frame_product (A : System T) {p : ℝ} (hp : 0 < p) :
    frameSum (state (weight T p hp) * A) = block (state (weight T p hp)) * frameSum A := by
  rw [frameSum,frameSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← layer_times,← mul_assoc,← scalar_mul]
  congr 2
  apply weight_congr
  rw [total_prod,total_weight,Pi.mul_apply]

variable [Nonempty T]

theorem level_pos (A : System T) : 0 < level A :=
  Finset.sum_pos (fun _ _ => total_pos _ _) Finset.univ_nonempty

theorem frame_system (A : System T) : ∃ B, block B = frameSum A := by
  cases h : frameSum A with
  | nil =>
    obtain ⟨j⟩ := ‹Nonempty T›
    have e := frame_value A j
    rw [h] at e
    exact ((add_pos (total_pos A j) (level_pos A)).ne (show 0 = _ from e)).elim
  | block B => exact ⟨B,rfl⟩

def frame (A : System T) : System T := Classical.choose (frame_system A)
def extra (A : System T) : System T := state (weight T (level A) (level_pos A))

theorem block_frame (A : System T) : block (frame A) = frameSum A :=
  Classical.choose_spec (frame_system A)

theorem frame_total (A : System T) : totalMass (frame A) = totalMass (A+extra A) := by
  rw [total_sum,extra,total_weight,← mass_block,block_frame]
  exact funext (frame_value A)

theorem frame_sum (A B : System T) : frame (A+B) = frame A + frame B := by
  apply Layer.block.inj
  rw [layer_plus,block_frame,block_frame,block_frame,frame_add]

theorem extra_sum (A B : System T) : extra (A+B) = extra A + extra B := by
  rw [extra,extra,extra,← scalar_sum]
  apply weight_congr
  simp only [level,total_sum,Pi.add_apply,Finset.sum_add_distrib]

theorem frame_scaled (A : System T) {p : ℝ} (hp : 0 < p) :
    frame (state (weight T p hp) * A) = state (weight T p hp) * frame A := by
  apply Layer.block.inj
  rw [layer_times,block_frame,block_frame,frame_product]

theorem extra_scaled (A : System T) {p : ℝ} (hp : 0 < p) :
    extra (state (weight T p hp) * A) = state (weight T p hp) * extra A := by
  rw [extra,extra,← scalar_mul]
  apply weight_congr
  simp only [level,total_prod,total_weight,Pi.mul_apply,Finset.mul_sum]

theorem frame_eq {A B : System T} (h : totalMass A = totalMass B) : frame A = frame B := by
  apply Layer.block.inj
  rw [block_frame,block_frame,frameSum,frameSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_congr (hb := total_pos B i) (congrFun h i)]

theorem extra_eq {A B : System T} (h : totalMass A = totalMass B) : extra A = extra B := by
  unfold extra
  apply weight_congr
  simp only [level,h]

end PacketSystems.Lift
