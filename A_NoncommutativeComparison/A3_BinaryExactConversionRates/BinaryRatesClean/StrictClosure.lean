import GroupedRate
import ClosedRates

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory Set

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) {R : ℝ}

include hz hy

theorem strict_from_closed (c : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    StrictAt Z B R := by
  intro r hr lt
  have st := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  by_contra f
  have h : blockSlopes (plainBlocks Z B) ⊆ Iic r := by
    rintro _ ⟨n,m,hn,b,rfl⟩
    exact le_of_not_gt (fun e => f (eventual_of_better_block st hn b hr e))
  exact lt.not_ge (closure_minimal h isClosed_Iic c)

theorem strict_eventual (nn : 0 ≤ R) :
    StrictAt Z B R ↔ R ∈ closure (eventualRates (plainBlocks Z B)) := by
  constructor
  · intro h
    rcases nn.eq_or_lt with e | p
    · rw [← e]
      have st := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
      exact subset_closure (show (0 : ℝ) ∈ eventualRates (plainBlocks Z B) from
        ⟨le_rfl, 0, fun n _ => by simpa using st.empty n⟩)
    have s : Ico 0 R ⊆ eventualRates (plainBlocks Z B) :=
      fun r v => ⟨v.1, h r v.1 v.2⟩
    apply closure_mono s
    rw [closure_Ico p.ne]
    exact ⟨nn,le_rfl⟩
  · exact fun c => strict_from_closed hz hy
      (closure_minimal eventual_block_closure isClosed_closure c)

theorem strict_closure (nn : 0 ≤ R) :
    StrictAt Z B R ↔ R ∈ closure (blockSlopes (plainBlocks Z B)) :=
  ⟨fun h => closure_minimal eventual_block_closure isClosed_closure
      ((strict_eventual hz hy nn).mp h), strict_from_closed hz hy⟩

end ArcOrder
#print axioms ArcOrder.strict_from_closed
#print axioms ArcOrder.strict_eventual
#print axioms ArcOrder.strict_closure
