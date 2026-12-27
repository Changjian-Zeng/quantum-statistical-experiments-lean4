import LiftLinear

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

variable [Fintype T] [Nonempty T]

omit [Fintype T] [Nonempty T] in
theorem axis_identity (B : System T) (i : T) :
    let W := state (weight T (totalMass B i) (total_pos B i))
    totalMass (B * marker i + (W+W)) = totalMass ((B+B) + W * marker i) := by
  dsimp only
  simp only [total_sum,total_prod,total_weight]
  funext j
  simp only [Pi.add_apply,Pi.mul_apply,total_marker]
  split
  next e => rw [e]; ring
  ring

def derivative (s : Scale X) (i : T) (A : System T) := form s A - defect s A (marker i)

variable {s : Scale X} (hd : s.d = 0) {i : T}

include hd

theorem defect_mark (hi : ∀ A, H s A = totalMass A i) (A B : System T) :
    defect s (A*B) (marker i) =
      H s A * defect s B (marker i) + H s B * defect s A (marker i) + defect s A B := by
  have e := defect_balanced hd (axis_identity B i) A
  rw [defect_sum hd,defect_sum hd,defect_weight hd,defect_sum hd,
    defect_sum hd,defect_scaled hd] at e
  have k := defect_chain s A B (marker i)
  have m : H s (marker i) = 1 := by rw [hi,total_marker,ite_eq_left rfl]
  rw [m,defect_comm s A (B*_)] at k
  rw [defect_comm s B A,defect_comm s (marker _) A,← hi B] at e
  linarith

theorem derivative_sum (i : T) (A B : System T) :
    derivative s i (A+B) = derivative s i A + derivative s i B := by
  unfold derivative
  rw [form_sum hd,defect_sum hd]
  ring

theorem derivative_prod (hi : ∀ A, H s A = totalMass A i) (A B : System T) :
    derivative s i (A*B) = totalMass A i * derivative s i B +
      totalMass B i * derivative s i A := by
  unfold derivative
  rw [defect_mark hd hi,← hi,← hi]
  unfold defect
  ring

theorem derivative_mono (i : T) {A B : System T} (h : reaches A B) :
    derivative s i A ≤ derivative s i B := by
  have e := reaches_total h
  unfold derivative
  rw [defect_balanced hd e]
  exact sub_le_sub (form_mono hd h) le_rfl

theorem derivative_weight (i : T) {p : ℝ} (hp : 0 < p) :
    derivative s i (state (weight T p hp)) = 0 := by
  rw [derivative,form_weight hd,defect_weight hd,sub_zero]

theorem derivative_normal (i : T) (A : States T) :
    derivative s i (mass A) = s.p (s.f A) := by
  have e := (total_lift A).trans (total_weight T zero_lt_one).symm
  rw [derivative,defect_balanced hd e,defect_weight hd,sub_zero,form_normal hd (total_lift A),
    V,score_record s.hf]

omit hd in
theorem linear_derivation {f : States T → ℝ} (hf : Stable X f) (he : AffineRule f) :
    ∃ i : T, ∃ D : System T → ℝ,
      (∀ A B, D (A+B) = D A + D B) ∧
      (∀ A B, D (A*B) = totalMass A i * D B + totalMass B i * D A) ∧
      (∀ A B, reaches A B → D A ≤ D B) ∧
      (∀ p (hp : 0 < p), D (state (weight T p hp)) = 0) ∧
      (∀ Y, D (mass Y) = f Y) := by
  let u := linear hf he
  have hu : u.d = 0 := rfl
  obtain ⟨i,h⟩ := pivot hu
  exact ⟨i,derivative u i,derivative_sum hu i,derivative_prod hu h,
    fun _ _ q => derivative_mono hu i q,fun _ hp => derivative_weight hu i hp,derivative_normal hu i⟩

end PacketSystems.Lift
