import QuantumCommon.IndexExchange
import QuantumCommon.IndexOrderAllPairs
import QuantumCommon.IndexOrderExample
import QuantumCommon.MeanReference

/-! Two distinct notions of overlap and the exact value of a rate. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexUnit_rate (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (ha : (X i).PosDef) (hb : (Y i).PosDef)
    (hne : X i ≠ X j)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (h : F 1 1) (g : G 1 1)
    (hl : ∀ z ∈ upperBounds (eventualRates F), 1 ≤ z)
    (hk : ∀ z ∈ upperBounds (eventualRates G), 1 ≤ z) :
    IsLUB (eventualRates F) 1 ∧ IsLUB (eventualRates G) 1 := by
  have hs := fun k => indexDominated ha (hx k)
  have ht := fun k => indexDominated hb (hy k)
  obtain ⟨a,he⟩ := mean_dominant_score i j hx hs
  have b := (mean_dominant_score i j hy ht).1
  have ne := lt_of_le_of_ne a (Ne.symm (mt he.mp (Ne.symm hne)))
  have eq := le_antisymm (mean_dominant_bound i j hy hx ht (hg _ _ g))
    (mean_dominant_bound i j hx hy hs (hf _ _ h))
  constructor
  · simpa using mean_power_lub (F := F) a b (Or.inl ne) Nat.one_pos Nat.one_pos eq
      (fun k l t => mean_dominant_bound i j hx hy hs (hf k l t)) (by simpa using hl)
  · simpa using mean_power_lub (F := G) b a (Or.inr ne) Nat.one_pos Nat.one_pos eq.symm
      (fun k l t => mean_dominant_bound i j hy hx ht (hg k l t)) (by simpa using hk)

theorem indexAllPairs_one (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (h : indexAllPairs X Y 1 1) :
    ∀ z ∈ upperBounds (eventualRates (indexAllPairs X Y)), 1 ≤ z := by
  intro z hz
  rcases h with h|⟨K,f,d,D,hd,ho,h⟩
  · have hh : z ∈ upperBounds (eventualRates (plainBlocks X Y)) := by
      rintro _ ⟨hr,N,hN⟩
      exact hz ⟨hr,N,fun k hnk => Or.inl (hN k hnk)⟩
    rw [← plain_upper_eq X Y hx hy] at hh
    simpa using hh ⟨1,1,Nat.one_pos,h,rfl⟩
  · have hh : z ∈ upperBounds (eventualRates (fixedBlocks X Y D)) := by
      rintro _ ⟨hr,N,hN⟩
      exact hz ⟨hr,N,fun k hnk => Or.inr ⟨K,f,d,D,hd,ho,hN k hnk⟩⟩
    rw [← block_upper_eq (fixed_stable X Y D (fun j => (hx j).2) (fun j => (hy j).2))] at hh
    simpa using hh ⟨1,1,Nat.one_pos,h,rfl⟩

theorem indexStar_separation :
    IsLUB (eventualRates (witnessBlocks 0 indexStarX indexStarY)) 1 ∧
    IsLUB (eventualRates (witnessBlocks 0 indexStarY indexStarX)) 1 ∧
    ∀ n m, 0 < m → ¬ plainBlocks indexStarX indexStarY n m := by
  have h := indexUnit_rate (F := witnessBlocks 0 indexStarX indexStarY)
    (G := witnessBlocks 0 indexStarY indexStarX) 0 1 indexStarX_state indexStarY_state
    (indexStarX_pos 0) (indexStarY_pos 0) indexStarX_ne
    (fun _ _ t => t) (fun _ _ t => t) indexStar_forward indexStar_reverse
    (by simpa using mean_witness_rate 0 indexStarY_state indexStarX_state Nat.one_pos indexStar_forward)
    (by simpa using mean_witness_rate 0 indexStarX_state indexStarY_state Nat.one_pos indexStar_reverse)
  exact ⟨h.1,h.2,indexStar_impossible⟩

theorem indexParity_rates :
    IsLUB (eventualRates (indexAllPairs indexParityX indexParityY)) 1 ∧
    IsLUB (eventualRates (indexAllPairs indexParityY indexParityX)) 1 :=
  indexUnit_rate 0 1 indexParityX_state indexParityY_state
    (indexParityX_pos 0) (indexParityY_pos 0) indexParityX_ne
    (fun _ _ => indexAllPairs_witness 0) (fun _ _ => indexAllPairs_witness 0)
    indexParity_all_forward indexParity_all_reverse
    (indexAllPairs_one indexParityX_state indexParityY_state indexParity_all_forward)
    (indexAllPairs_one indexParityY_state indexParityX_state indexParity_all_reverse)

end QuantumCommon
