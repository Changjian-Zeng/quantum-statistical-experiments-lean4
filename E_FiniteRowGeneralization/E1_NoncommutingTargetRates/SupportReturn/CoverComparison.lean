import ReturnRates
import AuxiliaryChoice
import CommonWitness
import ConsecutiveBlocks

noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory CatalystCenterPetz
open scoped Kronecker ENNReal

variable {ι I J G : Type} [Fintype ι] [Fintype I] [Fintype J] [Fintype G]
    [DecidableEq I] [DecidableEq J] [DecidableEq G]
    {X : ι → Sq I} {Y : ι → Sq J} {K : ι → Sq G}

theorem variable_return_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (coveredBlocks X Y) = asymptoticRateOf (plainBlocks X Y) := by
  have g := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have empty (n) : coveredBlocks X Y n 0 := plain_to_covered hx (g.empty n)
  have down {n m k} (h : coveredBlocks X Y n m) (le : k ≤ m) : coveredBlocks X Y n k := by
    obtain ⟨L,f,d,D,hd,hc,b⟩ := h
    have t := fixed_stable X Y D (fun i => (hx i).2) (fun i => (hy i).2)
    exact ⟨L,f,d,D,hd,hc,t.down b le⟩
  rw [rate_eq_floor_of_down empty down,rate_eq_floor g]
  exact (covered_rates hx hy).2

theorem common_vector_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i)) (hv : CommonWitness K) :
    asymptoticRateOf (fixedBlocks X Y K) = asymptoticRateOf (plainBlocks X Y) := by
  rw [rate_eq_blocks (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)),
    rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  exact ofReal_sup_eq_of_upper_eq (covered_fixed_upper hx hy hk hv.covers)

theorem witness_return_iff_prepared (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : CommonWitness X) :
    (∃ (L : Type) (_f : Fintype L) (_d : DecidableEq L) (D : ι → Sq L),
      (∀ i, IsQuantumState (D i)) ∧ CommonWitness D ∧
      Exact (fun i => X i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i)) ↔ PreparedReturn X Y := by
  rw [← covered_return_iff_prepared_return hx hy]
  unfold CoveredReturn
  simp only [covers_iff_commonWitness h]

/-- Original equal-copy success on all large inputs has two consecutive
witnesses. One of these blocks alone already supplies the auxiliary. -/
theorem original_comparison (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    (EventuallyFloor (plainBlocks X Y) 1 ↔
       ∃ n : ℕ, 0 < n ∧ plainBlocks X Y n n ∧ plainBlocks X Y (n+1) (n+1)) ∧
    ((∃ n : ℕ, 0 < n ∧ plainBlocks X Y n n) → CoveredReturn X Y) ∧
    (CoveredReturn X Y ↔ PreparedReturn X Y) ∧
    (CoveredReturn X Y → ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), 1 ≤ r) := by
  refine ⟨plain_one_iff_consecutive hx hy,fun h => ?_,
    covered_return_iff_prepared_return hx hy,?_⟩
  · exact (covered_return_iff_prepared_return hx hy).mpr (prepared_return_of_block hx hy h)
  rintro ⟨L,f,d,D,hd,hc,g⟩
  exact covered_single_bound hx hy hd hc g

end QuantumCommon
