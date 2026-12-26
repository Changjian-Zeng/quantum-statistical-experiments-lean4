import QuantumCommon.BinSandwich

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}


variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}

theorem binTotal_one (hx : ∀ i, IsQuantumState (X i))
    (hu : binFailure X < 1) (hb : ∀ i, IsQuantumState (B i))
    (fb : (B 0).PosDef) (v : Exact B Y) : ∃ p, plainBlocks X Y p 1 := by
  obtain ⟨a,ha,hd⟩ := mean_psd_scale fb (hb 1).1
  obtain ⟨he,hz,ht,hq,hr⟩ := binMiss_data (Z := X 1) (hx 0)
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).eventually
    (gt_mem_nhds ha)).exists
  have hi := binFlag_supply p (hx 0) (hx 1) he hz ht hq hr
  have hf := (binStart_prepare (hb 0) (hb 1) (pow_nonneg hq p) (pow_le_one₀ hq hr)).mpr
    (binPadding_reduce (hb 1).1 (le_of_lt hp) hd)
  have hin : ![X 0,X 1] = X := by funext i; fin_cases i <;> rfl
  have hout : ![B 0,B 1] = B := by funext i; fin_cases i <;> rfl
  rw [hin] at hi
  rw [hout] at hf
  exact ⟨p,(plain_one_iff X Y p).mpr (exact_trans (exact_trans hi hf) v)⟩

/-- Under reversible faithful presentations, both minima exist for every
    output length. The additive error depends only on the source. -/
theorem binTotal_min (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (fa : (A 0).PosDef) (fb : (B 0).PosDef)
    (p : Exact X A) (u : Exact A X) (s : Exact Y B) (v : Exact B Y) :
    ∃ L : ℕ, ∀ m : ℕ, ∃ a b, IsLeast {n | plainBlocks X Y n m} a ∧
      IsLeast {n | BinFixedTest A B L n m} b ∧ b ≤ a ∧
        a ≤ b + binFlagCount (5/2) (binFailure X) := by
  obtain ⟨L,hL⟩ := binSandwich_cost hx hu ha hb fa fb p u s v
  obtain ⟨j,hj⟩ := binTotal_one hx hu hb fb v
  have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  refine ⟨L,fun m => ?_⟩
  rcases hL m with ⟨he,_⟩ | h
  · have hmem : j*m ∈ {n | plainBlocks X Y n m} := by
      change plainBlocks X Y (j*m) m
      simpa only [one_mul] using repeat_block st hj m
    rw [he] at hmem
    exact False.elim hmem
  · exact h
end QuantumCommon
