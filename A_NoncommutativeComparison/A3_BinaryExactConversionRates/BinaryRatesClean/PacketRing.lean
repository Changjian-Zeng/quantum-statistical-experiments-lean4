import PacketLaws

noncomputable section
namespace JointGrid
set_option maxHeartbeats 2200000
variable {L : Type} {w : L → ℝ} {X Y Z T : Packet L}

def packetSetoid (w : L → ℝ) : Setoid (Packet L) where
  r := Equivalent w
  iseqv := {
    refl := fun X => ⟨Across.refl w X.val,Across.refl w X.val⟩
    symm := fun a => ⟨a.2,a.1⟩
    trans := fun a b => ⟨a.1.trans b.1,b.2.trans a.2⟩ }

def Space (w : L → ℝ) := Quotient (packetSetoid w)

def tag (w : L → ℝ) (X : Packet L) : Space w := Quotient.mk (packetSetoid w) X

theorem tag_surj (w : L → ℝ) : Function.Surjective (tag w) :=
  Quotient.mk_surjective

theorem tag_eq : tag w X = tag w Y ↔ Equivalent w X Y :=
  Quotient.eq

theorem equiv_sum (hs : SumLaw w) (h : Equivalent w X Y) (g : Equivalent w Z T) :
    Equivalent w (X.sum Z) (Y.sum T) := ⟨hs h.1 g.1,hs h.2 g.2⟩

theorem equiv_prod (hw : OpenPowers w) (h : Equivalent w X Y) (g : Equivalent w Z T) :
    Equivalent w (X.prod Z) (Y.prod T) := by
  have hu := fun i => (hw i).2.1
  exact ⟨(h.1.right hu Z.val).trans (g.1.left hu Y.val),
    (h.2.right hu T.val).trans (g.2.left hu X.val)⟩

def packetAdd (hs : SumLaw w) : Space w → Space w → Space w :=
  Quotient.map₂ (sa := packetSetoid w) (sb := packetSetoid w) (sc := packetSetoid w)
    Packet.sum (fun _ _ a _ _ b => equiv_sum hs a b)

def packetMul (hw : OpenPowers w) : Space w → Space w → Space w :=
  Quotient.map₂ (sa := packetSetoid w) (sb := packetSetoid w) (sc := packetSetoid w)
    Packet.prod (fun _ _ a _ _ b => equiv_prod hw a b)

@[instance_reducible]
def packetRing (hw : OpenPowers w) (hs : SumLaw w) : CommSemiring (Space w) := by
  let a := packetAdd hs
  let m := packetMul hw
  let z := tag w (Packet.zero L)
  let u := tag w (Packet.one L)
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

theorem tag_operations (hw : OpenPowers w) (hs : SumLaw w) (X Y : Packet L) :
    let _ := packetRing hw hs
    tag w X + tag w Y = tag w (X.sum Y) ∧ tag w X * tag w Y = tag w (X.prod Y) ∧
      (0 : Space w) = tag w (Packet.zero L) ∧ (1 : Space w) = tag w (Packet.one L) :=
  ⟨rfl,rfl,rfl,rfl⟩

end JointGrid
#print axioms JointGrid.packetSetoid
#print axioms JointGrid.Space
#print axioms JointGrid.tag
#print axioms JointGrid.tag_surj
#print axioms JointGrid.tag_eq
#print axioms JointGrid.equiv_sum
#print axioms JointGrid.equiv_prod
#print axioms JointGrid.packetAdd
#print axioms JointGrid.packetMul
#print axioms JointGrid.packetRing
#print axioms JointGrid.tag_operations