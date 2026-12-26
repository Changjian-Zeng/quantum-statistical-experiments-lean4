import PowerReading

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder

variable {L : Type} (P : L → Prop)

def trim (X : Packet L) : Packet {i // P i} where
  D := X.D
  val := fun i => X.val i.val
  hp := fun i => X.hp i.val

def pad (Y : Packet {i // P i}) : Packet L := by
  classical
  refine { D := Y.D, val := fun i => if h : P i then Y.val ⟨i,h⟩ else 1, hp := ?_ }
  intro i
  split
  · exact Y.hp _
  · exact Matrix.PosDef.one

theorem pad_keep (Y : Packet {i // P i}) (i : L) (hi : P i) :
    (pad P Y).val i = Y.val ⟨i,hi⟩ := by
  simp [pad,hi]

theorem pad_skip (Y : Packet {i // P i}) (i : L) (hi : ¬ P i) :
    (pad P Y).val i = 1 := by
  simp [pad,hi]
  rfl

theorem trim_pad (Y : Packet {i // P i}) : trim P (pad P Y) = Y := by
  cases Y with
  | mk D val hp =>
    unfold trim pad
    congr 1
    funext i
    simp [i.property]

theorem trim_sum (X Y : Packet L) : trim P (X.sum Y) = (trim P X).sum (trim P Y) := rfl

theorem trim_prod (X Y : Packet L) : trim P (X.prod Y) = (trim P X).prod (trim P Y) := rfl

theorem trim_one : trim P (Packet.one L) = Packet.one {i // P i} := rfl

theorem trim_zero : trim P (Packet.zero L) = Packet.zero {i // P i} := rfl

theorem trim_tensor (X : Packet L) (n : ℕ) : trim P (X.tensor n) = (trim P X).tensor n := rfl

theorem trim_across {w : L → ℝ} {X Y : Packet L} (h : Across w X.val Y.val) :
    Across (fun i : {i // P i} => w i.val) (trim P X).val (trim P Y).val := by
  obtain ⟨Φ,hΦ⟩ := h
  exact ⟨Φ,fun i => hΦ i.val⟩

theorem pull_reading {w : L → ℝ} {f : Packet {i // P i} → ℝ}
    (r : Reading (fun i : {i // P i} => w i.val) f) :
    Reading w (fun X => f (trim P X)) where
  one := r.one
  add := fun X Y => r.add (trim P X) (trim P Y)
  mul := fun X Y => r.mul (trim P X) (trim P Y)
  mono := fun h => r.mono (trim_across P h)

end SingleSign

#print axioms SingleSign.trim
#print axioms SingleSign.pad
#print axioms SingleSign.pad_keep
#print axioms SingleSign.pad_skip
#print axioms SingleSign.trim_pad
#print axioms SingleSign.trim_sum
#print axioms SingleSign.trim_prod
#print axioms SingleSign.trim_one
#print axioms SingleSign.trim_zero
#print axioms SingleSign.trim_tensor
#print axioms SingleSign.trim_across
#print axioms SingleSign.pull_reading
