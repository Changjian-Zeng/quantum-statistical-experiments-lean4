import PinnedPairLaws

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open QuantumCommon
set_option maxHeartbeats 2200000
variable {X Y Z T : Packet (Fin 2)}

def packetSetoid : Setoid (Packet (Fin 2)) where
  r := Mutual
  iseqv := {
    refl := fun X => ⟨exact_id X.val, exact_id X.val⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h g => ⟨exact_trans h.1 g.1,exact_trans g.2 h.2⟩ }

def Space := Quotient packetSetoid
def tag (X : Packet (Fin 2)) : Space := Quotient.mk packetSetoid X
theorem tag_surj : Function.Surjective tag := Quotient.mk_surjective
theorem tag_eq : tag X = tag Y ↔ Mutual X Y := Quotient.eq

def packetAdd : Space → Space → Space := Quotient.map₂ Packet.sum
  (fun _ _ h _ _ g => ⟨pair_sum h.1 g.1, pair_sum h.2 g.2⟩)
def packetMul : Space → Space → Space := Quotient.map₂ Packet.prod
  (fun _ _ h _ _ g => ⟨pair_prod h.1 g.1, pair_prod h.2 g.2⟩)

instance packetRing : CommSemiring Space := by
  let a := packetAdd
  let m := packetMul
  let z := tag (Packet.zero (Fin 2))
  let u := tag (Packet.one (Fin 2))
  have ac (x y : Space) : a x y = a y x := by
    obtain ⟨X,rfl⟩ := tag_surj x
    obtain ⟨Y,rfl⟩ := tag_surj y
    exact tag_eq.mpr (packet_add_comm X Y)
  have mc (x y : Space) : m x y = m y x := by
    obtain ⟨X,rfl⟩ := tag_surj x
    obtain ⟨Y,rfl⟩ := tag_surj y
    exact tag_eq.mpr (packet_mul_comm X Y)
  have az (x : Space) : a x z = x := by
    obtain ⟨X,rfl⟩ := tag_surj x
    exact tag_eq.mpr (packet_add_zero X)
  have mz (x : Space) : m x z = z := by
    obtain ⟨X,rfl⟩ := tag_surj x
    exact tag_eq.mpr (packet_mul_zero X)
  have mu (x : Space) : m x u = x := by
    obtain ⟨X,rfl⟩ := tag_surj x
    exact tag_eq.mpr (packet_mul_one X)
  have ld (x y t : Space) : m x (a y t) = a (m x y) (m x t) := by
    obtain ⟨X,rfl⟩ := tag_surj x
    obtain ⟨Y,rfl⟩ := tag_surj y
    obtain ⟨T,rfl⟩ := tag_surj t
    exact tag_eq.mpr (packet_mul_add X Y T)
  let _ : Zero Space := ⟨z⟩
  let _ : Add Space := ⟨a⟩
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
      obtain ⟨X,rfl⟩ := tag_surj x
      obtain ⟨Y,rfl⟩ := tag_surj y
      obtain ⟨T,rfl⟩ := tag_surj t
      exact tag_eq.mpr (packet_add_assoc X Y T)
    mul_assoc := by
      intro x y t
      obtain ⟨X,rfl⟩ := tag_surj x
      obtain ⟨Y,rfl⟩ := tag_surj y
      obtain ⟨T,rfl⟩ := tag_surj t
      exact tag_eq.mpr (packet_mul_assoc X Y T) }

def Rel (x y : Space) : Prop := Quotient.lift₂ (fun X Y => Exact X.val Y.val)
  (by intro X Y Z T h g; exact propext ⟨fun p => exact_trans (exact_trans h.2 p) g.1, fun p => exact_trans (exact_trans h.1 p) g.2⟩) x y
theorem rel_tag : Rel (tag X) (tag Y) ↔ Exact X.val Y.val := Iff.rfl
theorem rel_refl (x : Space) : Rel x x := by obtain ⟨X,rfl⟩:=tag_surj x; exact exact_id _
theorem rel_trans {x y z : Space} : Rel x y → Rel y z → Rel x z := by
  obtain ⟨X,rfl⟩:=tag_surj x; obtain ⟨Y,rfl⟩:=tag_surj y; obtain ⟨Z,rfl⟩:=tag_surj z
  exact fun a b => exact_trans (rel_tag.mp a) (rel_tag.mp b)
theorem rel_add {x y z t : Space} : Rel x y → Rel z t → Rel (x+z) (y+t) := by
  obtain ⟨X,rfl⟩:=tag_surj x; obtain ⟨Y,rfl⟩:=tag_surj y; obtain ⟨Z,rfl⟩:=tag_surj z; obtain ⟨T,rfl⟩:=tag_surj t
  exact fun a b => pair_sum (rel_tag.mp a) (rel_tag.mp b)
theorem rel_mul {x y : Space} : Rel x y → ∀ z, Rel (x*z) (y*z) := by
  intro h z; obtain ⟨X,rfl⟩:=tag_surj x; obtain ⟨Y,rfl⟩:=tag_surj y; obtain ⟨Z,rfl⟩:=tag_surj z
  exact pair_prod (rel_tag.mp h) (exact_id _)

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.packetSetoid
#print axioms PinnedRates.Faithful.Space
#print axioms PinnedRates.Faithful.tag
#print axioms PinnedRates.Faithful.tag_surj
#print axioms PinnedRates.Faithful.tag_eq
#print axioms PinnedRates.Faithful.packetAdd
#print axioms PinnedRates.Faithful.packetMul
#print axioms PinnedRates.Faithful.packetRing
#print axioms PinnedRates.Faithful.Rel
#print axioms PinnedRates.Faithful.rel_tag
#print axioms PinnedRates.Faithful.rel_refl
#print axioms PinnedRates.Faithful.rel_trans
#print axioms PinnedRates.Faithful.rel_add
#print axioms PinnedRates.Faithful.rel_mul
