import LiftLaws

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type}

def Pins (w : L → ℝ) (X Y : Packet (Option L)) : Prop :=
  ∃ Φ : CPTPMap X.D Y.D, Φ.apply (X.val none) = Y.val none ∧
    ∀ i, Full Φ (X.val (some i)) (Y.val (some i)) (w i) 0

def PairEq (w : L → ℝ) (X Y : Packet (Option L)) : Prop :=
  Pins w X Y ∧ Pins w Y X

variable {w : L → ℝ} {X Y Z T : Packet (Option L)}

theorem Pins.refl (w : L → ℝ) (X : Packet (Option L)) : Pins w X X :=
  ⟨CPTPMap.id X.D, CPTPMap.id_apply _, fun _ => full_self _ _⟩

theorem Pins.trans (p : Pins w X Y) (q : Pins w Y Z) : Pins w X Z := by
  obtain ⟨Φ, h, a⟩ := p
  obtain ⟨Ψ, k, b⟩ := q
  exact ⟨Ψ.comp Φ, by rw [CPTPMap.comp_apply, h, k],
    fun i => by simpa only [add_zero] using (a i).trans (b i)⟩

theorem Pins.move (p : Pins w X Y) (hw : OpenPowers w)
    (e : Z.D ≃ X.D) (f : T.D ≃ Y.D)
    (hz : ∀ i, (X.val i).submatrix e e = Z.val i)
    (ht : ∀ i, (Y.val i).submatrix f f = T.val i) : Pins w Z T := by
  obtain ⟨Φ, h, a⟩ := p
  refine ⟨relabel e f Φ, ?_, ?_⟩
  · rw [← hz, ← ht, relabel_apply, h]
  · intro i
    rw [← hz, ← ht]
    exact (a i).move (hw i).2.1 e f

theorem pair_move (hw : OpenPowers w) (e : X.D ≃ Y.D)
    (h : ∀ i, (Y.val i).submatrix e e = X.val i) : PairEq w X Y :=
  ⟨(Pins.refl w Y).move hw e (Equiv.refl Y.D) h (fun _ => rfl),
    (Pins.refl w Y).move hw (Equiv.refl Y.D) e (fun _ => rfl) h⟩

theorem Pins.left (p : Pins w X Y) (hw : OpenPowers w) (Z : Packet (Option L)) :
    Pins w (Z.prod X) (Z.prod Y) := by
  obtain ⟨Φ, h, a⟩ := p
  refine ⟨amp Z.D Φ, ?_, fun i => (a i).push (hw i).2.1 (Z.val (some i))⟩
  change (amp Z.D Φ).apply (Z.val none ⊗ₖ X.val none) = Z.val none ⊗ₖ Y.val none
  rw [amp_kron, h]

theorem Pins.right (p : Pins w X Y) (hw : OpenPowers w) (Z : Packet (Option L)) :
    Pins w (X.prod Z) (Y.prod Z) :=
  (p.left hw Z).move hw (Equiv.prodComm X.D Z.D) (Equiv.prodComm Y.D Z.D)
    (fun i => kron_comm (Z.val i) (X.val i)) (fun i => kron_comm (Z.val i) (Y.val i))

theorem Pins.sum (p : Pins w X Y) (hw : OpenPowers w) (q : Pins w Z T) :
    Pins w (X.sum Z) (Y.sum T) := by
  obtain ⟨Φ, h, a⟩ := p
  obtain ⟨Ψ, k, b⟩ := q
  refine ⟨JointLift.sumChannel Φ Ψ, ?_, fun i => JointLift.full_sum (a i) (b i) (hw i).2.1⟩
  change (JointLift.sumChannel Φ Ψ).apply (fromBlocks (X.val none) 0 0 (Z.val none)) =
    fromBlocks (Y.val none) 0 0 (T.val none)
  rw [JointLift.sum_apply]
  change fromBlocks (Φ.apply (X.val none)) 0 0 (Ψ.apply (Z.val none)) =
    fromBlocks (Y.val none) 0 0 (T.val none)
  rw [h, k]

end PinnedRates

#print axioms PinnedRates.Pins
#print axioms PinnedRates.PairEq
#print axioms PinnedRates.Pins.refl
#print axioms PinnedRates.Pins.trans
#print axioms PinnedRates.Pins.move
#print axioms PinnedRates.pair_move
#print axioms PinnedRates.Pins.left
#print axioms PinnedRates.Pins.right
#print axioms PinnedRates.Pins.sum

