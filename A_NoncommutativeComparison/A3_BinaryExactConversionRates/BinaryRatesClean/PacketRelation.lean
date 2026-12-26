import PacketRing
import UnitScalar
import PacketAux

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory
set_option maxHeartbeats 2200000
variable {L : Type} {w : L → ℝ}

def Below (w : L → ℝ) (x y : Space w) : Prop :=
  Quotient.lift₂ (s₁ := packetSetoid w) (s₂ := packetSetoid w)
    (fun X Y => Across w X.val Y.val) (by
      intro X Y Z T h g
      change Equivalent w X Z at h
      change Equivalent w Y T at g
      exact propext ⟨fun a => (h.2.trans a).trans g.1,fun b => (h.1.trans b).trans g.2⟩) x y

theorem below_tag {X Y : Packet L} : Below w (tag w X) (tag w Y) ↔ Across w X.val Y.val :=
  Iff.rfl

theorem order_rules (hw : OpenPowers w) (hs : SumLaw w) :
    let _ := packetRing hw hs
    (∀ x, Below w x x) ∧
    (∀ {x y z}, Below w x y → Below w y z → Below w x z) ∧
    (∀ {x y u v}, Below w x y → Below w u v → Below w (x+u) (y+v)) ∧
    (∀ {x y}, Below w x y → ∀ z, Below w (x*z) (y*z)) ∧
    (∀ x, Below w 0 x) := by
  intro inst
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨X,rfl⟩ := tag_surj w x
    exact Across.refl w X.val
  · intro x y z
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨Z,rfl⟩ := tag_surj w z
    exact fun a b => (below_tag.mp a).trans (below_tag.mp b)
  · intro x y u v
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨U,rfl⟩ := tag_surj w u
    obtain ⟨V,rfl⟩ := tag_surj w v
    exact fun a b => hs (below_tag.mp a) (below_tag.mp b)
  · intro x y a z
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨Z,rfl⟩ := tag_surj w z
    exact (below_tag.mp a).right (fun i => (hw i).2.1) Z.val
  · intro x
    obtain ⟨X,rfl⟩ := tag_surj w x
    let _ : IsEmpty (Packet.zero L).D := (inferInstance : IsEmpty Empty)
    exact empty_across w (Packet.zero L).val X.val

theorem tag_nonempty (hw : OpenPowers w) (hs : SumLaw w) {X : Packet L} :
    let _ := packetRing hw hs
    tag w X ≠ 0 → Nonempty X.D := by
  intro inst hx
  by_contra he
  let _ : IsEmpty X.D := not_nonempty_iff.mp he
  exact hx (tag_eq.mpr (packet_zero hw X))

theorem tag_nonzero (hw : OpenPowers w) (hs : SumLaw w) {X : Packet L} [Nonempty X.D] :
    let _ := packetRing hw hs
    tag w X ≠ 0 := by
  intro inst he
  change tag w X = tag w (Packet.zero L) at he
  obtain ⟨Φ,_⟩ := (tag_eq.mp he).1
  obtain ⟨i⟩ := ‹Nonempty X.D›
  have ep := congrArg (fun m : Sq X.D => m i i) Φ.trace_preserving
  let _ : IsEmpty (Packet.zero L).D := (inferInstance : IsEmpty Empty)
  simp [Matrix.sum_apply,Matrix.mul_apply] at ep

end JointGrid
#print axioms JointGrid.Below
#print axioms JointGrid.below_tag
#print axioms JointGrid.order_rules
#print axioms JointGrid.tag_nonempty
#print axioms JointGrid.tag_nonzero