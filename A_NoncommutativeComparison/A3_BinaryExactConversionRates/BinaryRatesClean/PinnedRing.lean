import PinnedRingLaws

noncomputable section
namespace PinnedRates
open JointGrid (Packet OpenPowers)
set_option maxHeartbeats 2200000
variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

def packetSetoid (w : L → ℝ) : Setoid (Packet (Option L)) where
  r := PairEq w
  iseqv := {
    refl := fun X => ⟨Pins.refl w X,Pins.refl w X⟩
    symm := fun a => ⟨a.2,a.1⟩
    trans := fun a b => ⟨a.1.trans b.1,b.2.trans a.2⟩ }

def Space (w : L → ℝ) := Quotient (packetSetoid w)

def tag (w : L → ℝ) (X : Packet (Option L)) : Space w := Quotient.mk (packetSetoid w) X

theorem tag_surj (w : L → ℝ) : Function.Surjective (tag w) :=
  Quotient.mk_surjective

theorem tag_eq : tag w X = tag w Y ↔ PairEq w X Y :=
  Quotient.eq

theorem equiv_sum (hw : OpenPowers w) (h : PairEq w X Y) (g : PairEq w Z T) :
    PairEq w (X.sum Z) (Y.sum T) := ⟨h.1.sum hw g.1,h.2.sum hw g.2⟩

theorem equiv_prod (hw : OpenPowers w) (h : PairEq w X Y) (g : PairEq w Z T) :
    PairEq w (X.prod Z) (Y.prod T) := by
  exact ⟨(h.1.right hw Z).trans (g.1.left hw Y),
    (h.2.right hw T).trans (g.2.left hw X)⟩

def packetAdd (hw : OpenPowers w) : Space w → Space w → Space w :=
  Quotient.map₂ (sa := packetSetoid w) (sb := packetSetoid w) (sc := packetSetoid w)
    Packet.sum (fun _ _ a _ _ b => equiv_sum hw a b)

def packetMul (hw : OpenPowers w) : Space w → Space w → Space w :=
  Quotient.map₂ (sa := packetSetoid w) (sb := packetSetoid w) (sc := packetSetoid w)
    Packet.prod (fun _ _ a _ _ b => equiv_prod hw a b)

@[instance_reducible]
def packetRing (hw : OpenPowers w) : CommSemiring (Space w) := by
  let a := packetAdd hw
  let m := packetMul hw
  let z := tag w (Packet.zero (Option L))
  let u := tag w (Packet.one (Option L))
  have ac (x y : Space w) : a x y = a y x := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    exact tag_eq.mpr (packet_add_comm hw X Y)
  have mc (x y : Space w) : m x y = m y x := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    exact tag_eq.mpr (packet_mul_comm hw X Y)
  have az (x : Space w) : a x z = x := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    exact tag_eq.mpr (packet_add_zero hw X)
  have mz (x : Space w) : m x z = z := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    exact tag_eq.mpr (packet_mul_zero hw X)
  have mu (x : Space w) : m x u = x := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    exact tag_eq.mpr (packet_mul_one hw X)
  have ld (x y t : Space w) : m x (a y t) = a (m x y) (m x t) := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨T,rfl⟩ := tag_surj w t
    exact tag_eq.mpr (packet_mul_add hw X Y T)
  let _ : Zero (Space w) := ⟨z⟩
  let _ : Add (Space w) := ⟨a⟩
  exact {
    zero := z
    one := u
    add := a
    mul := m
    nsmul := nsmulRec
    add_comm := ac
    mul_comm := mc
    add_zero := az
    zero_add := fun x => (ac z x).trans (az x)
    mul_zero := mz
    zero_mul := fun x => (mc z x).trans (mz x)
    mul_one := mu
    one_mul := fun x => (mc u x).trans (mu x)
    left_distrib := ld
    right_distrib := fun x y t => (mc _ t).trans
      ((ld t x y).trans (congrArg₂ a (mc t x) (mc t y)))
    add_assoc := by
      intro x y t
      obtain ⟨X,rfl⟩ := tag_surj w x
      obtain ⟨Y,rfl⟩ := tag_surj w y
      obtain ⟨T,rfl⟩ := tag_surj w t
      exact tag_eq.mpr (packet_add_assoc hw X Y T)
    mul_assoc := by
      intro x y t
      obtain ⟨X,rfl⟩ := tag_surj w x
      obtain ⟨Y,rfl⟩ := tag_surj w y
      obtain ⟨T,rfl⟩ := tag_surj w t
      exact tag_eq.mpr (packet_mul_assoc hw X Y T) }

theorem tag_operations (hw : OpenPowers w) (X Y : Packet (Option L)) :
    let _ := packetRing hw
    tag w X + tag w Y = tag w (X.sum Y) ∧ tag w X * tag w Y = tag w (X.prod Y) ∧
      (0 : Space w) = tag w (Packet.zero (Option L)) ∧ (1 : Space w) = tag w (Packet.one (Option L)) :=
  ⟨rfl,rfl,rfl,rfl⟩

def Below (w : L → ℝ) (x y : Space w) : Prop :=
  Quotient.lift₂ (s₁ := packetSetoid w) (s₂ := packetSetoid w)
    (fun X Y => Pins w X Y) (by
      intro X Y Z T h g
      change PairEq w X Z at h
      change PairEq w Y T at g
      exact propext ⟨fun a => (h.2.trans a).trans g.1,fun b => (h.1.trans b).trans g.2⟩) x y

theorem below_tag {X Y : Packet (Option L)} : Below w (tag w X) (tag w Y) ↔ Pins w X Y :=
  Iff.rfl

theorem order_rules (hw : OpenPowers w) :
    let _ := packetRing hw
    (∀ x, Below w x x) ∧
    (∀ {x y z}, Below w x y → Below w y z → Below w x z) ∧
    (∀ {x y u v}, Below w x y → Below w u v → Below w (x+u) (y+v)) ∧
    (∀ {x y}, Below w x y → ∀ z, Below w (x*z) (y*z)) := by
  intro inst
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨X,rfl⟩ := tag_surj w x
    exact Pins.refl w X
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
    exact fun a b => (below_tag.mp a).sum hw (below_tag.mp b)
  · intro x y a z
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨Z,rfl⟩ := tag_surj w z
    exact (below_tag.mp a).right hw Z

end PinnedRates
#print axioms PinnedRates.packetSetoid
#print axioms PinnedRates.Space
#print axioms PinnedRates.tag
#print axioms PinnedRates.tag_surj
#print axioms PinnedRates.tag_eq
#print axioms PinnedRates.equiv_sum
#print axioms PinnedRates.equiv_prod
#print axioms PinnedRates.packetAdd
#print axioms PinnedRates.packetMul
#print axioms PinnedRates.packetRing
#print axioms PinnedRates.tag_operations
#print axioms PinnedRates.Below
#print axioms PinnedRates.below_tag
#print axioms PinnedRates.order_rules
