import LiftScale

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

def delta (s : Scale X) (A B Z : System T) :=
  V s (A*Z+B) - V s (A+B)

def influence (s : Scale X) (A B : System T) := delta s A B (U s)

variable (s : Scale X)

theorem unit_total : totalMass (U s) = 1 := total_lift _

theorem val_nonneg (A : System T) : 0 ≤ V s A := by
  rw [← s.zero]
  exact s.mono.monotone (s.hf.pos (rep A))

theorem delta_mono (A B : System T) {Z W : System T}
    (hz : totalMass Z = 1) (hw : totalMass W = 1) (h : V s Z ≤ V s W) :
    delta s A B Z ≤ delta s A B W := by
  obtain ⟨Y,rfl⟩ := as_record hz
  obtain ⟨D,rfl⟩ := as_record hw
  let R := A*mass Y+B
  let S := A*mass D+B
  have m : totalMass R = totalMass S := by
    simp only [R,S,total_sum,total_prod,total_lift]
  have u := (rep_record R).symm
  have v := (rep_record S).symm
  change mass (rep R) = inverse R * (A*mass Y+B) at u
  rw [mul_add,← mul_assoc] at u
  change mass (rep R) = inverse R*A*mass Y + inverse R*B at u
  rw [← inverse_eq m] at v
  change mass (rep S) = inverse R * (A*mass D+B) at v
  rw [mul_add,← mul_assoc] at v
  have b := s.mono.le_iff_le.mp h
  rw [score_record s.hf,score_record s.hf] at b
  have c := s.hf.bound _ _ _ _
    (inverse R*A) (inverse R*B) u v b
  exact sub_le_sub (show V s R ≤ V s S from s.mono.monotone c.1) le_rfl

theorem delta_pos (A B : System T) {Z : System T} (hz : totalMass Z = 1) :
    0 ≤ delta s A B Z := by
  have e := delta_mono s A B (total_one _) hz
    (by rw [val_one]; exact val_nonneg s _)
  simpa only [delta,mul_one,sub_self] using e

theorem delta_product (A B : System T) {Z W : System T}
    (hz : totalMass Z = 1) (hw : totalMass W = 1) :
    delta s A B (Z*W) = delta s A B W + delta s A B Z * J s W := by
  have h := val_exchange s (A := A*Z*W) (B := A*W) (C := B) (D := B*W)
    (by simp only [total_prod,hz,mul_one])
    (by rw [total_prod,hw,mul_one])
  rw [← add_mul,← add_mul,val_prod,val_prod] at h
  unfold delta J
  rw [← mul_assoc]
  linarith

theorem delta_exponential (hd : s.d ≠ 0) (A B : System T) {Z : System T}
    (hz : totalMass Z = 1) : delta s A B Z = influence s A B * V s Z := by
  have e := delta_product s A B hz (unit_total s)
  have k := delta_product s A B (unit_total s) hz
  rw [mul_comm] at k
  unfold J at e k
  rw [val_source] at e
  unfold influence
  apply mul_left_cancel₀ hd
  linarith

end PacketSystems.Lift
