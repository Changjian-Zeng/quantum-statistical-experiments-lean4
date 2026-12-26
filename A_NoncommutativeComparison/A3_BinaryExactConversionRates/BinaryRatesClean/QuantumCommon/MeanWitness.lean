import QuantumCommon.MeanDualRebase
import QuantumCommon.MeanFrameRebase
import QuantumCommon.MeanBlockRebase

/-! The auxiliary may vary at every block. Only its overlaps with
one designated label are required, with no uniform lower bound. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J H L τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L]
    {X : τ → Sq I} {Y : τ → Sq J} {A : τ → Sq H} {B : τ → Sq L} {n m : ℕ}

def witnessBlocks (i : τ) (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  plainBlocks X Y n m ∨
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ j, IsQuantumState (D j)) ∧ (∀ j, D i * D j ≠ 0) ∧ fixedBlocks X Y D n m

theorem mean_witness_transport {i : τ} (hf : Exact A X) (h : witnessBlocks i X Y n m)
    (hg : Exact Y B) : witnessBlocks i A B n m := by
  rcases h with h|⟨K,f,d,D,hk,he,h⟩
  · exact Or.inl (mean_plain_transport hf h hg)
  · exact Or.inr ⟨K,f,d,D,hk,he,mean_fixed_transport hf h hg⟩

theorem mean_witness_anchor (i : τ) (hr : (X i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : witnessBlocks i X Y n m) : anchorBlocks i X Y n m := by
  rcases h with h|⟨K,f,d,D,hk,he,h⟩
  · exact Or.inl h
  obtain ⟨V,hv,hi,hs,h'⟩ := mean_rebase_fixed i hr hx hy hk he h
  apply frame_rebase i hv _ h'
  rwa [hi]

theorem mean_anchor_witness {i : τ} (h : anchorBlocks i X Y n m) :
    witnessBlocks i X Y n m := by
  rcases h with h|⟨K,f,d,D,hi,hk,h⟩
  · exact Or.inl h
  refine Or.inr ⟨K,f,d,D,hk,fun j hj => ?_,h⟩
  have hz : D j = 0 := hi.isUnit.mul_left_cancel (hj.trans (Matrix.mul_zero _).symm)
  have htr := (hk j).2
  rw [hz,trace_zero] at htr
  exact zero_ne_one htr

theorem mean_witness_eq (i : τ) (hr : (X i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j)) :
    witnessBlocks i X Y = anchorBlocks i X Y := by
  funext a b
  exact propext ⟨mean_witness_anchor i hr hx hy,mean_anchor_witness⟩

end QuantumCommon