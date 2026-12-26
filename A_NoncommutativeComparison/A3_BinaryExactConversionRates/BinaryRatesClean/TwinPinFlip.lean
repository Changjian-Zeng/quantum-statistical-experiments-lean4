import TwinPinCompare
import PairPinResidual
import BinaryPinPower
import BothMeshes
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

open JointGrid (Packet)
open QuantumCommon BlockDiagMemory QCert AnchorLift Real Matrix
variable {X Y : Packet (Fin 2)}

def flipPacket (X : Packet (Fin 2)) : Packet (Fin 2) where
  D := X.D
  val := reverseRows X.val
  hp i := by
    fin_cases i
    · exact X.hp 1
    · exact X.hp 0

def flipped : Space →+* Space where
  toFun := Quotient.lift (s := packetSetoid) (fun X => tag (flipPacket X)) (by
    intro X Y h
    change Mutual X Y at h
    exact tag_eq.mpr ⟨reverse_exact h.1,reverse_exact h.2⟩)
  map_one' := by
    change tag (flipPacket (Packet.one _)) = tag (Packet.one _)
    exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))
  map_zero' := by
    change tag (flipPacket (Packet.zero _)) = tag (Packet.zero _)
    exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))
  map_add' := by
    intro x y
    obtain ⟨X,rfl⟩ := tag_surj x
    obtain ⟨Y,rfl⟩ := tag_surj y
    change tag (flipPacket (X.sum Y)) = tag ((flipPacket X).sum (flipPacket Y))
    exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))
  map_mul' := by
    intro x y
    obtain ⟨X,rfl⟩ := tag_surj x
    obtain ⟨Y,rfl⟩ := tag_surj y
    change tag (flipPacket (X.prod Y)) = tag ((flipPacket X).prod (flipPacket Y))
    exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))

theorem flip_tag (X : Packet (Fin 2)) : flipped (tag X) = tag (flipPacket X) := rfl

theorem flip_twice (x : Space) : flipped (flipped x) = x := by
  obtain ⟨X,rfl⟩ := tag_surj x
  rw [flip_tag,flip_tag]
  exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))

theorem flip_rel (h : Rel x y) : Rel (flipped x) (flipped y) := by
  obtain ⟨X,rfl⟩ := tag_surj x
  obtain ⟨Y,rfl⟩ := tag_surj y
  rw [flip_tag,flip_tag,rel_tag]
  exact reverse_exact (rel_tag.mp h)

theorem flip_label (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    flipped (label a b ha hb) = label b a hb ha := by
  rw [label,flip_tag,label]
  exact tag_eq.mpr (pair_reindex (Equiv.refl _) (by intro i; fin_cases i <;> rfl))

theorem flip_mass (x : Space) : mass 0 (flipped x) = mass 1 x := by
  obtain ⟨X,rfl⟩ := tag_surj x
  rfl

theorem flip_norm (h : N (tag X)) : N (tag (flipPacket X)) :=
  (normal_tag _).mpr (reverse_state ((normal_tag X).mp h))

theorem flip_limit (h : fcLimit X.val Y.val {0} = 0) :
    fcLimit (flipPacket X).val (flipPacket Y).val {1} = 0 :=
  (reverse_limit X.val Y.val).trans h

theorem tag_scale (X : Packet (Fin 2)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tag (splitScale X a b ha hb) = label a b ha hb * tag X := by
  symm
  apply tag_eq.mpr
  apply pair_reindex (Equiv.punitProd X.D)
  intro i
  exact PinnedRates.scalar_action (if i = 0 then a else b) (X.val i)

theorem read_positive (f : Space →+* ℝ) (p : ∀ x, 0 ≤ f x)
    (mono : ∀ {x y : Space}, Rel x y → f x ≤ f y)
    {d : ℝ} (form : ∀ (a b : ℝ) (ha : 0<a) (hb : 0<b), f (label a b ha hb) = a^d*b^(1-d))
    (hx : N x) : 0 < f x := by
  obtain ⟨a,b,s,t,ha,hb,hs,ht,q⟩ := label_supply x hx
  apply lt_of_lt_of_le _ (mono q)
  rw [map_add]
  exact add_pos_of_pos_of_nonneg (by rw [form]; positivity) (p _)

end TwinPin
#print axioms TwinPin.flipPacket
#print axioms TwinPin.flipped
#print axioms TwinPin.flip_tag
#print axioms TwinPin.flip_twice
#print axioms TwinPin.flip_rel
#print axioms TwinPin.flip_label
#print axioms TwinPin.flip_mass
#print axioms TwinPin.flip_norm
#print axioms TwinPin.flip_limit
#print axioms TwinPin.tag_scale
#print axioms TwinPin.read_positive