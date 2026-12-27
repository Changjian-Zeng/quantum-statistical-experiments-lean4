import PacketStates
import OrderTests

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {F : System T → ℝ}

def packetRead (F : System T → ℝ) (X : Packet T) : ℝ :=
  if h : Nonempty X.D then F (state ⟨X,h⟩) else 0

theorem packet_value (F : System T → ℝ) (X : Packet T) (h : Nonempty X.D) :
    packetRead F X = F (state ⟨X,h⟩) := dite_eq_left h

theorem packet_zero (F : System T → ℝ) (X : Packet T) [IsEmpty X.D] :
    packetRead F X = 0 := dite_eq_right (not_nonempty_iff.mpr inferInstance)

theorem packet_mass (F : System T → ℝ) (X : States T) :
    packetRead F X.val.val = F (mass X) := packet_value F _ X.val.property

theorem packet_pos (h : ∀ A, 0 < F A) (X : Packet T) (e : Nonempty X.D) :
    0 < packetRead F X := by rw [packet_value F X e]; exact h _

theorem packet_nonneg (h : ∀ A, 0 < F A) (X : Packet T) : 0 ≤ packetRead F X := by
  cases isEmpty_or_nonempty X.D with
  | inl z => exact (packet_zero F X).symm.le
  | inr p => exact (packet_pos h X p).le

theorem packet_sum_left (F : System T → ℝ) (X Y : Packet T) [IsEmpty X.D] :
    packetRead F (X.sum Y) = packetRead F Y := by
  cases isEmpty_or_nonempty Y.D with
  | inl z =>
    let : IsEmpty (X.sum Y).D := inferInstanceAs (IsEmpty (X.D ⊕ Y.D))
    rw [packet_zero,packet_zero]
  | inr ny =>
    rw [packet_value F (X.sum Y) (ny.map Sum.inr),packet_value F Y ny]
    apply congrArg F
    apply relabel_eq (Equiv.emptySum X.D Y.D)
    intro i
    ext a b : 1
    change X.D ⊕ Y.D at a b
    cases a with
    | inl x => exact isEmptyElim x
    | inr x =>
      cases b with
      | inl y => exact isEmptyElim y
      | inr y => rfl

theorem packet_sum_right (F : System T → ℝ) (X Y : Packet T) [IsEmpty Y.D] :
    packetRead F (X.sum Y) = packetRead F X := by
  cases isEmpty_or_nonempty X.D with
  | inl z => rw [packet_sum_left,packet_zero,packet_zero]
  | inr nx =>
    rw [packet_value F (X.sum Y) (nx.map Sum.inl),packet_value F X nx]
    apply congrArg F
    apply relabel_eq (Equiv.sumEmpty X.D Y.D)
    intro i
    ext a b : 1
    change X.D ⊕ Y.D at a b
    cases a with
    | inr x => exact isEmptyElim x
    | inl x =>
      cases b with
      | inr y => exact isEmptyElim y
      | inl y => rfl

theorem packet_add (h : ∀ A B, F (A+B) = F A + F B) (X Y : Packet T) :
    packetRead F (X.sum Y) = packetRead F X + packetRead F Y := by
  cases isEmpty_or_nonempty X.D with
  | inl z => rw [packet_sum_left,packet_zero F X,zero_add]
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inl z => rw [packet_sum_right,packet_zero F Y,add_zero]
    | inr ny =>
      rw [packet_value F (X.sum Y) (nx.map Sum.inl),packet_value F X nx,packet_value F Y ny]
      exact h (state ⟨X,nx⟩) (state ⟨Y,ny⟩)

theorem packet_mul (h : ∀ A B, F (A*B) = F A * F B) (X Y : Packet T) :
    packetRead F (X.prod Y) = packetRead F X * packetRead F Y := by
  cases isEmpty_or_nonempty X.D with
  | inl z =>
    let : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
    rw [packet_zero,packet_zero F X,zero_mul]
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inl z =>
      let : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
      rw [packet_zero,packet_zero F Y,mul_zero]
    | inr ny =>
      rw [packet_value F (X.prod Y) (nx.elim fun x => ny.map (Prod.mk x)),
        packet_value F X nx,packet_value F Y ny]
      exact h (state ⟨X,nx⟩) (state ⟨Y,ny⟩)

theorem packet_exact_iff [Nonempty T] (X Y : Packet T) (e : Exact X.val Y.val) :
    Nonempty X.D ↔ Nonempty Y.D := by
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨Φ,hΦ⟩ := e
  have tr : (X.val i).trace = (Y.val i).trace := (Φ.apply_trace _).symm.trans
    (congrArg Matrix.trace (hΦ i))
  constructor
  · intro nx
    by_contra! h
    have v := (X.hp i).trace_pos
    rw [tr,show Y.val i = 0 from Subsingleton.elim _ _,trace_zero] at v
    exact lt_irrefl _ v
  · intro ny
    by_contra! h
    have v := (Y.hp i).trace_pos
    rw [← tr,show X.val i = 0 from Subsingleton.elim _ _,trace_zero] at v
    exact lt_irrefl _ v

theorem packet_forward [Nonempty T] (h : ∀ A B, reaches A B → F B ≤ F A) :
    Forward (packetRead F) := by
  intro X Y e
  cases isEmpty_or_nonempty X.D with
  | inl z =>
    let : IsEmpty Y.D := not_nonempty_iff.mp ((packet_exact_iff X Y e).not.mp
      (not_nonempty_iff.mpr z))
    rw [packet_zero,packet_zero]
  | inr nx =>
    rw [packet_value F X nx,packet_value F Y ((packet_exact_iff X Y e).mp nx)]
    exact h _ _ e

theorem packet_backward [Nonempty T] (h : ∀ A B, reaches A B → F A ≤ F B) :
    Backward (packetRead F) := by
  intro X Y e
  cases isEmpty_or_nonempty X.D with
  | inl z =>
    let : IsEmpty Y.D := not_nonempty_iff.mp ((packet_exact_iff X Y e).not.mp
      (not_nonempty_iff.mpr z))
    rw [packet_zero,packet_zero]
  | inr nx =>
    rw [packet_value F X nx,packet_value F Y ((packet_exact_iff X Y e).mp nx)]
    exact h _ _ e

end PacketSystems.Lift
