import QuantumCommon.MeanReference
import QuantumCommon.MeanFrameWitness
import QuantumCommon.MeanBlockDomainWitness

/-! One attained block and a compatible reverse rate. The support
requirement is imposed only on the forward source. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J κ τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] {X : τ → Sq I} {Y : τ → Sq J} {K : τ → Sq κ}
    {n m : ℕ}

theorem mean_attained_plain (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : plainBlocks X Y n m) :
    plainBlocks Y X m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z :=
  mean_reference_plain i hx hy hs (mean_domain_plain i hx hy hs hm h) hm h

theorem mean_attained_fixed (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hk : ∀ j, IsQuantumState (K j)) (hs : ∀ j, supportedIn (X j) (X i))
    (hl : ∀ j, supportedIn (K j) (K i)) (hm : 0 < m) (h : fixedBlocks X Y K n m) :
    fixedBlocks Y X K m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z :=
  mean_reference_fixed i hx hy hk hs
    (mean_domain_anchor i hx hy hs hm (frame_rebase i hk hl h)) hl hm h

theorem mean_attained_both (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : witnessBlocks i X Y n m) :
    witnessBlocks i Y X m n ↔
      ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z :=
  mean_reference_both i hx hy hs (mean_domain_witness i hx hy hs hm h) hm h

theorem mean_attained_cancel (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : plainBlocks X Y n m) :
    witnessBlocks i Y X m n ↔ plainBlocks Y X m n :=
  (mean_attained_both i hx hy hs hm (Or.inl h)).trans (mean_attained_plain i hx hy hs hm h).symm

variable {P : Fin 2 → Sq I} {Q : Fin 2 → Sq J}

theorem mean_binary_plain (i : Fin 2)
    (hp : ∀ j, IsQuantumState (P j)) (hq : ∀ j, IsQuantumState (Q j))
    (hs : ∀ j, supportedIn (P j) (P i)) (hm : 0 < m) (h : plainBlocks P Q n m) :
    plainBlocks Q P m n ↔
      ∀ z ∈ upperBounds (eventualRates (overlapBlocks Q P)), (n:ℝ)/m ≤ z := by
  rw [← frame_witness_overlap i Q P]
  exact mean_attained_plain i hp hq hs hm h

theorem mean_binary_assisted (i : Fin 2)
    (hp : ∀ j, IsQuantumState (P j)) (hq : ∀ j, IsQuantumState (Q j))
    (hs : ∀ j, supportedIn (P j) (P i)) (hm : 0 < m) (h : overlapBlocks P Q n m) :
    overlapBlocks Q P m n ↔
      ∀ z ∈ upperBounds (eventualRates (overlapBlocks Q P)), (n:ℝ)/m ≤ z := by
  rw [← frame_witness_overlap i P Q] at h
  rw [← frame_witness_overlap i Q P]
  exact mean_attained_both i hp hq hs hm h

end QuantumCommon