import FactorOrder
import FlagOrder
import SumOrder
import ZeroChannel

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L G : Type} [Fintype G] [DecidableEq G]
    {w : L → ℝ} {A : L → Sq D} {B : L → Sq O} {C : L → Sq F} {E : L → Sq G}

theorem across_sum (hu : ∀ i, w i < 1) (h : Across w A B) (k : Across w C E) :
    Across w (fun i => fromBlocks (A i) 0 0 (C i)) (fun i => fromBlocks (B i) 0 0 (E i)) := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨Ψ,hΨ⟩ := k
  exact ⟨sumChannel Φ Ψ,fun i => full_sum (hΦ i) (hΨ i) (hu i)⟩

theorem across_cancel (hu : ∀ i, w i < 1) (p : ∃ i, 0 < w i ∧ IsUnit (C i))
    (h : Across w (fun i => fromBlocks (A i) 0 0 (C i)) (fun i => fromBlocks (B i) 0 0 (C i))) :
    Across w A B := by
  obtain ⟨Φ,hΦ⟩ := h
  exact cancel_sum hu p hΦ

theorem across_add_iff (hu : ∀ i, w i < 1) (p : ∃ i, 0 < w i ∧ IsUnit (C i)) :
    Across w (fun i => fromBlocks (A i) 0 0 (C i)) (fun i => fromBlocks (B i) 0 0 (C i)) ↔
      Across w A B :=
  ⟨across_cancel hu p,fun h => across_sum hu h (Across.refl w C)⟩

theorem across_finite [Nonempty D] (hu : ∀ i, w i < 1)
    (p : ∃ i, 0 < w i ∧ IsUnit (C i)) :
    ¬ Across w (fun i => fromBlocks (A i) 0 0 (C i)) C := by
  rintro ⟨Φ,h⟩
  obtain ⟨i,hs,hw⟩ := p
  exact no_cancel_empty (h i) hs (hu i) hw

theorem across_zero [IsEmpty D] (hu : ∀ i, w i < 1) : Across w A B :=
  ⟨emptyChannel D O,fun i => empty_full _ _ _ (hu i) _⟩

theorem across_split (hu : ∀ i, w i < 1) (A : L → Sq D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let X := fun i => weight (a+b) (w i) (A i)
    let Y := fun i => fromBlocks (weight a (w i) (A i)) 0 0 (weight b (w i) (A i))
    Across w X Y ∧ Across w Y X := by
  intro X Y
  obtain ⟨Φ,Ψ,h⟩ := scale_add (D:=D) ha hb
  exact ⟨⟨Φ,fun i => (h _ (hu i) (A i)).1⟩,⟨Ψ,fun i => (h _ (hu i) (A i)).2⟩⟩

end JointLift
#print axioms JointLift.across_sum
#print axioms JointLift.across_cancel
#print axioms JointLift.across_add_iff
#print axioms JointLift.across_finite
#print axioms JointLift.across_zero
#print axioms JointLift.across_split
