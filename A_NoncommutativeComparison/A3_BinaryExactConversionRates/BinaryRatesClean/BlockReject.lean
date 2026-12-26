import DualExistence
import BlockStrict

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory Set

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

def blockTests (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (b : ℝ)/a ∧ ∀ k : ℕ, 0 < k →
    Reject (fcBlock Z (a*k)) (fcBlock B (b*k)) (fun _ => 1)}

include hz hy

theorem reject_exact : Reject Z B (fun _ => 1) ↔ ¬ Exact Z B := by
  have e : fcMass ∅ 0 = fun _ => 1 := by
    funext i
    simp [fcMass]
  rw [reject_iff hz hy, ← fcZero (J := ∅) hz hy]
  simp [FcAt, e]

theorem block_criterion {R : ℝ} :
    StrictAt Z B R ↔ R ∈ lowerBounds (blockTests Z B) := by
  rw [strict_ratios hz hy]
  constructor
  · rintro f _ ⟨a,b,ha,hb,rfl,p⟩
    apply le_of_not_gt
    intro lt
    obtain ⟨k,hk,g⟩ := f a b ha hb lt
    exact (reject_exact (fcBlock_state hz (a*k)) (fcBlock_state hy (b*k))).mp (p k hk) g
  · intro f a b ha hb lt
    by_contra! p
    apply lt.not_ge
    apply f
    refine ⟨a,b,ha,hb,rfl,fun k hk => ?_⟩
    exact (reject_exact (fcBlock_state hz (a*k)) (fcBlock_state hy (b*k))).mpr (p k hk)

end ArcOrder
#print axioms ArcOrder.blockTests
#print axioms ArcOrder.reject_exact
#print axioms ArcOrder.block_criterion
