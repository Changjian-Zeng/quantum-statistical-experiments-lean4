import PhasePush

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CongruentForms SphereCalculus
open scoped MatrixOrder ComplexOrder

variable {L J : Type}

def tiltBack (W : Packet L) (f : J → L) (y : J → ℝ) : Packet J :=
  tiltPacket (packetOf (fun j => W.val (f j)) (fun j => W.hp (f j))) y

variable [Fintype L] [Fintype J]

theorem tilted_read (W : Packet L) (f : J → L) (k : PhaseLabel J) (y : J → ℝ) :
    (readOp k (tiltBack W f y))⁻¹ =
      Real.exp (CircleLimits.slope (freq k) y) • (readOp (pushLabel f k) W)⁻¹ := by
  let X := packetOf (fun j => W.val (f j)) (fun j => W.hp (f j))
  have a : readOp k X = readOp (pushLabel f k) W :=
    read_pull (pushLabel f k) W k f (fun _ => rfl)
  have t : readOp k (tiltBack W f y) =
      Real.exp (-CircleLimits.slope (freq k) y) • readOp (pushLabel f k) W :=
    (phase_tilt k X y).trans (congrArg (Real.exp (-CircleLimits.slope (freq k) y) • ·) a)
  refine (congrArg (fun A : Sq W.D => A⁻¹) t).trans ?_
  apply Matrix.inv_eq_right_inv
  rw [Real.exp_neg, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀
    (Real.exp_pos _).ne', Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (read_pos (pushLabel f k) W).isUnit)]

theorem tilted_left (W : Packet L) (i : PhaseLabel L) (s t : ℝ) (p : 0 < s) :
    (readOp (pushLabel (Sum.inl : L → L ⊕ L) i)
      (tiltBack W (Sum.elim id id)
        (Sum.elim (fun _ => Real.log s) (fun _ => Real.log t))))⁻¹ =
      s • (readOp i W)⁻¹ := by
  rw [tilted_read, pull_value]
  simp only [Sum.elim_inl, flat_slope, Real.exp_log p]
  rfl

theorem tilted_right (W : Packet L) (i : PhaseLabel L) (s t : ℝ) (q : 0 < t) :
    (readOp (pushLabel (Sum.inr : L → L ⊕ L) i)
      (tiltBack W (Sum.elim id id)
        (Sum.elim (fun _ => Real.log s) (fun _ => Real.log t))))⁻¹ =
      t • (readOp i W)⁻¹ := by
  rw [tilted_read, pull_value]
  simp only [Sum.elim_inr, flat_slope, Real.exp_log q]
  rfl

end CircleRead

#print axioms CircleRead.tiltBack
#print axioms CircleRead.tilted_read
#print axioms CircleRead.tilted_left
#print axioms CircleRead.tilted_right
