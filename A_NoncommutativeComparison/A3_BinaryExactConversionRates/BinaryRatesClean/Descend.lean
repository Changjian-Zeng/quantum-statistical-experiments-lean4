import LineWeights
import TrimPacket
import AnyShift

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L] [DecidableEq L] {P : L → Prop} {w : L → ℝ}
    {f : Packet L → ℝ}

theorem trim_read_le (hw : OpenPowers w) (r : Reading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) {X Y : Packet L}
    (h : Across (fun i : {i // P i} => w i.val) (trim P X).val (trim P Y).val) :
    f X ≤ f Y := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨x,hx,ac⟩ := partial_shift hw (P := P) (X := X) (Y := Y) (Φ := Φ)
    (fun i hi => hΦ ⟨i,hi⟩)
  exact (r.mono ac).trans_eq (shift_inactive hw r off hx Y)

theorem trim_read_eq (hw : OpenPowers w) (r : Reading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) {X Y : Packet L}
    (h : trim P X = trim P Y) : f X = f Y := by
  apply le_antisymm
  · apply trim_read_le hw r off
    rw [h]
    exact Across.refl _ _
  · apply trim_read_le hw r off
    rw [h]
    exact Across.refl _ _

theorem descend_reading (hw : OpenPowers w) (r : Reading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) :
    ∃ g : Packet {i // P i} → ℝ, Reading (fun i : {i // P i} => w i.val) g ∧
      ∀ X, f X = g (trim P X) := by
  let g := fun Y : Packet {i // P i} => f (pad P Y)
  have e (X : Packet L) : f X = g (trim P X) :=
    trim_read_eq hw r off (trim_pad P (trim P X)).symm
  refine ⟨g,⟨?_,?_,?_,?_⟩,e⟩
  · rw [← trim_one,← e,r.one]
  · intro X Y
    have h := r.add (pad P X) (pad P Y)
    rw [e,trim_sum,trim_pad,trim_pad] at h
    exact h
  · intro X Y
    have h := r.mul (pad P X) (pad P Y)
    rw [e,trim_prod,trim_pad,trim_pad] at h
    exact h
  · intro X Y h
    apply trim_read_le hw r off (X := pad P X) (Y := pad P Y)
    rw [trim_pad,trim_pad]
    exact h

end SingleSign

#print axioms SingleSign.trim_read_le
#print axioms SingleSign.trim_read_eq
#print axioms SingleSign.descend_reading
