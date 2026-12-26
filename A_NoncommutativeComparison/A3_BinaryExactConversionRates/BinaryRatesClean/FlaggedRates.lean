import TwinFlag
import StrictClosure

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def twinValues (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (b : ℝ) / a ∧
    (0 < anchorLimit Z B a b ∨ 0 < anchorLimit (swapPair Z) (swapPair B) a b)}

theorem twin_zero_iff (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin) {R : ℝ} :
    R ∈ lowerBounds (twinValues Z B) ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ) / a < R →
      anchorLimit Z B a b = 0 ∧ anchorLimit (swapPair Z) (swapPair B) a b = 0 := by
  constructor
  · intro p a b ha hb lt
    have nn : 0 ≤ anchorLimit Z B a b :=
      (fcLimit_spec (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
        (anchor_feasible hz hy t.le a b)).2.1
    have rev : 0 ≤ anchorLimit (swapPair Z) (swapPair B) a b :=
      (fcLimit_spec (swap_state (fcBlock_state (swap_state hz) a))
        (swap_state (fcBlock_state (swap_state hy) b))
        (anchor_feasible (swap_state hz) (swap_state hy) (anchor_swap t.ge) a b)).2.1
    exact ⟨le_antisymm (le_of_not_gt fun q => lt.not_ge (p ⟨a, b, ha, hb, rfl, Or.inl q⟩)) nn,
      le_antisymm (le_of_not_gt fun q => lt.not_ge (p ⟨a, b, ha, hb, rfl, Or.inr q⟩)) rev⟩
  · rintro p x ⟨a, b, ha, hb, rfl, q⟩
    apply le_of_not_gt
    intro lt
    obtain ⟨z, w⟩ := p a b ha hb lt
    exact q.elim (fun l => l.ne' z) (fun l => l.ne' w)

theorem twin_lower (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    {R : ℝ} (f : StrictAt Z B R) : R ∈ lowerBounds (twinValues Z B) :=
  (twin_zero_iff hz hy t).mpr fun _ _ ha hb lt =>
    twin_required hz hy t ha hb (fun r hr l => f r hr (l.trans lt))

theorem twin_iff (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin) {R : ℝ} :
    R ∈ lowerBounds (twinValues Z B) ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ) / a < R →
      FlaggedOne (swapPair (fcBlock Z a)) (swapPair (fcBlock B b)) ∧
      FlaggedOne (fcBlock Z a) (fcBlock B b) := by
  simp only [twin_zero_iff hz hy t, twin_flag hz hy h t]

end ArcOrder
#print axioms ArcOrder.twinValues
#print axioms ArcOrder.twin_zero_iff
#print axioms ArcOrder.twin_lower
#print axioms ArcOrder.twin_iff
