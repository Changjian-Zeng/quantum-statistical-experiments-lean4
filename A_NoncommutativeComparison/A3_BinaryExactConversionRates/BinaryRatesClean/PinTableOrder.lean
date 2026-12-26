import PinnedSystem
import SeparatePackets

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

def Dominates (w : L → ℝ) (X Y : Packet (Option L)) : Prop :=
  ∃ Φ : CPTPMap X.D Y.D, Φ.apply (X.val none) ≤ Y.val none ∧
    ∀ i, Full Φ (X.val (some i)) (Y.val (some i)) (w i) 0

theorem Pins.weaken (p : Pins w X Y) : Dominates w X Y := by
  obtain ⟨Φ,h,g⟩ := p
  exact ⟨Φ,h.le,g⟩

theorem Dominates.trans (p : Dominates w X Y) (q : Dominates w Y Z) : Dominates w X Z := by
  obtain ⟨Φ,h,a⟩ := p
  obtain ⟨Ψ,k,b⟩ := q
  refine ⟨Ψ.comp Φ, ?_, fun i => by simpa only [add_zero] using (a i).trans (b i)⟩
  rw [CPTPMap.comp_apply]
  apply le_trans _ k
  rw [Matrix.le_iff, ← Ψ.apply_sub]
  exact Ψ.apply_posSemidef (Matrix.le_iff.mp h)

theorem Dominates.left (p : Dominates w X Y) (hw : OpenPowers w) (Z : Packet (Option L)) :
    Dominates w (Z.prod X) (Z.prod Y) := by
  obtain ⟨Φ,h,a⟩ := p
  refine ⟨JointGrid.amp Z.D Φ, ?_, fun i => (a i).push (hw i).2.1 (Z.val (some i))⟩
  change (JointGrid.amp Z.D Φ).apply (Z.val none ⊗ₖ X.val none) ≤ Z.val none ⊗ₖ Y.val none
  rw [JointGrid.amp_kron,Matrix.le_iff]
  have e (U V : Sq Y.D) : Z.val none ⊗ₖ (U - V) = Z.val none ⊗ₖ U - Z.val none ⊗ₖ V := by
    ext ⟨i,j⟩ ⟨u,v⟩ : 1
    simp only [kronecker_apply, Matrix.sub_apply, mul_sub]
  rw [← e]
  exact (Z.hp none).posSemidef.kronecker (Matrix.le_iff.mp h)

theorem Dominates.sum (p : Dominates w X Y) (hw : OpenPowers w) (q : Dominates w Z T) :
    Dominates w (X.sum Z) (Y.sum T) := by
  obtain ⟨Φ,h,a⟩ := p
  obtain ⟨Ψ,k,b⟩ := q
  refine ⟨JointLift.sumChannel Φ Ψ, ?_, fun i => JointLift.full_sum (a i) (b i) (hw i).2.1⟩
  change (JointLift.sumChannel Φ Ψ).apply (fromBlocks (X.val none) 0 0 (Z.val none)) ≤
    fromBlocks (Y.val none) 0 0 (T.val none)
  rw [JointLift.sum_apply]
  have v := blk_posSemidef (Matrix.le_iff.mp h) (Matrix.le_iff.mp k)
  rw [← blk_sub, ← Matrix.le_iff] at v
  exact v

theorem Dominates.mass (p : Dominates w X Y) :
    (X.val none).trace.re ≤ (Y.val none).trace.re := by
  obtain ⟨Φ,h,_⟩ := p
  have v := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [Matrix.trace_sub,Φ.apply_trace,Complex.sub_re,sub_nonneg] at v

def Weighted (w : L → ℝ) (x y : Space w) : Prop :=
  Quotient.lift₂ (s₁ := packetSetoid w) (s₂ := packetSetoid w)
    (fun X Y => Dominates w X Y) (by
      intro X Y Z T h g
      change PairEq w X Z at h
      change PairEq w Y T at g
      exact propext ⟨fun a => (h.2.weaken.trans a).trans g.1.weaken,
        fun b => (h.1.weaken.trans b).trans g.2.weaken⟩) x y

theorem weighted_tag : Weighted w (tag w X) (tag w Y) ↔ Dominates w X Y := Iff.rfl

theorem weighted_of_below {x y : Space w} (h : Below w x y) : Weighted w x y := by
  obtain ⟨X,rfl⟩ := tag_surj w x
  obtain ⟨Y,rfl⟩ := tag_surj w y
  exact (below_tag.mp h).weaken

theorem weighted_trans {x y z : Space w} (a : Weighted w x y) (b : Weighted w y z) :
    Weighted w x z := by
  obtain ⟨X,rfl⟩ := tag_surj w x
  obtain ⟨Y,rfl⟩ := tag_surj w y
  obtain ⟨Z,rfl⟩ := tag_surj w z
  exact (weighted_tag.mp a).trans (weighted_tag.mp b)

end PinnedRates
#print axioms PinnedRates.Dominates
#print axioms PinnedRates.Pins.weaken
#print axioms PinnedRates.Dominates.trans
#print axioms PinnedRates.Dominates.left
#print axioms PinnedRates.Dominates.sum
#print axioms PinnedRates.Dominates.mass
#print axioms PinnedRates.Weighted
#print axioms PinnedRates.weighted_tag
#print axioms PinnedRates.weighted_of_below
#print axioms PinnedRates.weighted_trans
