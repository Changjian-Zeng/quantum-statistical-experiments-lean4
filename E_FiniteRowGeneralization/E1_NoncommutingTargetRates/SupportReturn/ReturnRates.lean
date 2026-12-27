import ChannelCompression
import QuantumCommon.NativeRate
import QuantumCommon.RateSup

noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory CatalystCenterPetz
open scoped Kronecker ENNReal

variable {I J G ι : Type} [Fintype I] [Fintype J] [Fintype G]
    [DecidableEq I] [DecidableEq J] [DecidableEq G]
    {X : ι → Sq I} {Y : ι → Sq J} {K : ι → Sq G}

/-- Arbitrary finite auxiliary dimension. Each successful block can choose
a different auxiliary, with the same row incidence test. -/
def coveredBlocks (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : ι → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ CoversSource X K ∧ fixedBlocks X Y K n m

theorem plain_to_covered (hx : ∀ i, IsQuantumState (X i))
    {n m : ℕ} (h : plainBlocks X Y n m) : coveredBlocks X Y n m := by
  exact ⟨I,inferInstance,inferInstance,X,hx,fun _ _ e => e,exact_kron h (exact_id X)⟩

variable [Fintype ι]

theorem cover_slopes_upper (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    upperBounds (blockSlopes (coveredBlocks X Y)) = upperBounds (blockSlopes (plainBlocks X Y)) := by
  ext r
  constructor
  · rintro hr _ ⟨n,m,hn,h,rfl⟩
    exact hr ⟨n,m,hn,plain_to_covered hx h,rfl⟩
  rintro hr _ ⟨n,m,hn,⟨G,f,d,K,hk,hc,h⟩,rfl⟩
  rcases Nat.eq_zero_or_pos m with e|hm
  · subst m
    exact hr ⟨n,0,hn,exact_empty X Y (fun i => (hx i).2) n,rfl⟩
  exact covered_block_bound hx hy hk hc hn hm h r hr

theorem covered_fixed_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i)) (hc : CoversSource X K) :
    upperBounds (blockSlopes (fixedBlocks X Y K)) = upperBounds (blockSlopes (plainBlocks X Y)) := by
  ext r
  constructor
  · rintro hr _ ⟨n,m,hn,h,rfl⟩
    exact hr ⟨n,m,hn,exact_kron h (exact_id K),rfl⟩
  rw [← cover_slopes_upper hx hy]
  rintro hr _ ⟨n,m,hn,h,rfl⟩
  exact hr ⟨n,m,hn,⟨G,inferInstance,inferInstance,K,hk,hc,h⟩,rfl⟩

theorem covered_floor_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i)) (hc : CoversSource X K) :
    upperBounds (eventualRates (fixedBlocks X Y K)) = upperBounds (eventualRates (plainBlocks X Y)) := by
  rw [← block_upper_eq (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)),
    ← block_upper_eq (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  exact covered_fixed_upper hx hy hk hc

theorem covered_variable_floor_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    upperBounds (eventualRates (coveredBlocks X Y)) = upperBounds (eventualRates (plainBlocks X Y)) := by
  ext r
  constructor
  · rintro hr q ⟨hq,N,g⟩
    exact hr ⟨hq,N,fun n hn => plain_to_covered hx (g n hn)⟩
  intro hr q hq
  rw [← block_upper_eq (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    ← cover_slopes_upper hx hy] at hr
  exact eventual_le_block_bound hr hq.2

theorem covered_rates (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    sSup (ENNReal.ofReal '' blockSlopes (coveredBlocks X Y)) =
      sSup (ENNReal.ofReal '' blockSlopes (plainBlocks X Y)) ∧
    sSup (ENNReal.ofReal '' eventualRates (coveredBlocks X Y)) =
      sSup (ENNReal.ofReal '' eventualRates (plainBlocks X Y)) :=
  ⟨ofReal_sup_eq_of_upper_eq (cover_slopes_upper hx hy),
    ofReal_sup_eq_of_upper_eq (covered_variable_floor_upper hx hy)⟩

theorem covered_native {h a b c : ℕ} {A : Experiment h a} {B : Experiment h b}
    {D : Experiment h c} (ha : IsValidExperiment A) (hb : IsValidExperiment B)
    (hd : IsValidExperiment D) (hc : CoversSource A D) :
    catalyticAsymptoticRate A B D = unassistedAsymptoticRate A B := by
  rw [fixed_rate_native,plain_rate_native,rate_eq_blocks (fixed_native_stable A B D ha hb),
    rate_eq_blocks (plain_native_stable A B ha hb)]
  exact ofReal_sup_eq_of_upper_eq (covered_fixed_upper ((center_valid_iff A).mp ha)
    ((center_valid_iff B).mp hb) ((center_valid_iff D).mp hd) hc)

end QuantumCommon
