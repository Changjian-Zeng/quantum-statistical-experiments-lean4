import PinnedRing

noncomputable section
namespace PinnedRates
open JointGrid (OpenPowers Packet)
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}

theorem Pins.trace (h : Pins w X Y) : (X.val none).trace = (Y.val none).trace := by
  obtain ⟨Φ, hp, _⟩ := h
  rw [← hp, Φ.apply_trace]

theorem tag_nonempty (hw : OpenPowers w) {X : Packet (Option L)} :
    let _ := packetRing hw
    tag w X ≠ 0 → Nonempty X.D := by
  intro inst hx
  by_contra he
  let _ : IsEmpty X.D := not_nonempty_iff.mp he
  change tag w X ≠ tag w (Packet.zero (Option L)) at hx
  exact hx (tag_eq.mpr (pair_move hw (Equiv.equivOfIsEmpty X.D Empty)
    (fun _ => Subsingleton.elim _ _)))

def anchorMass (w : L → ℝ) : Space w → ℝ :=
  Quotient.lift (s := packetSetoid w) (fun X => (X.val none).trace.re) (by
    intro X Y h
    change PairEq w X Y at h
    exact congrArg Complex.re h.1.trace)

theorem mass_tag (w : L → ℝ) (X : Packet (Option L)) :
    anchorMass w (tag w X) = (X.val none).trace.re := rfl

def μ (hw : OpenPowers w) :
    let _ := packetRing hw
    Space w →+* ℝ := by
  let _ := packetRing hw
  refine { toFun := anchorMass w
           map_zero' := ?_
           map_one' := ?_
           map_add' := ?_
           map_mul' := ?_ }
  · change (1 : Sq Unit).trace.re = 1
    simp [Matrix.trace]
  · intro x y
    obtain ⟨X, rfl⟩ := tag_surj w x
    obtain ⟨Y, rfl⟩ := tag_surj w y
    change (X.val none ⊗ₖ Y.val none).trace.re =
      (X.val none).trace.re * (Y.val none).trace.re
    have im := (Complex.nonneg_iff.mp (X.hp none).posSemidef.trace_nonneg).2
    rw [trace_kronecker, Complex.mul_re, ← im, zero_mul, sub_zero]
  · change (1 : Sq Empty).trace.re = 0
    simp [Matrix.trace]
  · intro x y
    obtain ⟨X, rfl⟩ := tag_surj w x
    obtain ⟨Y, rfl⟩ := tag_surj w y
    change (fromBlocks (X.val none) 0 0 (Y.val none)).trace.re =
      (X.val none).trace.re + (Y.val none).trace.re
    simp [Matrix.trace, Fintype.sum_sum_type]

theorem μ_tag (hw : OpenPowers w) (X : Packet (Option L)) :
    let _ := packetRing hw
    μ hw (tag w X) = (X.val none).trace.re := rfl

theorem μ_eq (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ {x y : Space w}, Below w x y → μ hw x = μ hw y := by
  intro inst x y h
  obtain ⟨X, rfl⟩ := tag_surj w x
  obtain ⟨Y, rfl⟩ := tag_surj w y
  exact congrArg Complex.re (below_tag.mp h).trace

theorem μ_pos (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ {x : Space w}, x ≠ 0 → 0 < μ hw x := by
  intro inst x h
  obtain ⟨X, rfl⟩ := tag_surj w x
  have : Nonempty X.D := tag_nonempty hw h
  exact (Complex.pos_iff.mp (X.hp none).trace_pos).1

theorem tag_nonzero (hw : OpenPowers w) {X : Packet (Option L)} [Nonempty X.D] :
    let _ := packetRing hw
    tag w X ≠ 0 := by
  intro inst h
  have ht : 0 < μ hw (tag w X) := (Complex.pos_iff.mp (X.hp none).trace_pos).1
  rw [h, map_zero] at ht
  exact lt_irrefl _ ht

end PinnedRates

#print axioms PinnedRates.Pins.trace
#print axioms PinnedRates.tag_nonempty
#print axioms PinnedRates.anchorMass
#print axioms PinnedRates.mass_tag
#print axioms PinnedRates.μ
#print axioms PinnedRates.μ_tag
#print axioms PinnedRates.μ_eq
#print axioms PinnedRates.μ_pos
#print axioms PinnedRates.tag_nonzero
