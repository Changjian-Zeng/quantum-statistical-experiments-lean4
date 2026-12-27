import PureBoundary
import ReturnRates

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I} {σ : Sq J}

theorem mixed_source_slope (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (hτ : IsFaithfulState τ)
    (r : ℝ) (hr : 0 ≤ r) (hg : ∃ z ∈ blockSlopes (plainBlocks X Y), r < z) :
    ∃ a b : ℕ, 0 < a ∧ r < (b:ℝ)/a ∧
      ∀ᶠ t in 𝓝[<] (1:ℝ), plainBlocks (mixedRows X τ t) Y a b := by
  refine stable_source_slope hx hy ?_ (tendsto_pi_nhds.mp (mixedRows_limit X τ)) ?_ r hr hg
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht i
    exact mixture_state (hx i) hτ.isQuantumState ht
  · exact Eventually.of_forall fun _ _ _ e => by simp only [mixedRows,e]

theorem mixed_source_upper (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (hτ : IsFaithfulState τ) :
    upperBounds (blockSlopes (plainBlocks X Y)) =
      upperBounds (⋃ t : Set.Ioo (0:ℝ) 1, blockSlopes (plainBlocks (mixedRows X τ t) Y)) := by
  ext r
  constructor
  · intro hr z hz
    obtain ⟨t,n,m,hn,h,rfl⟩ := Set.mem_iUnion.mp hz
    exact hr ⟨n,m,hn,exact_trans (exact_power (mixedRows_exact hx hτ.isQuantumState t.2) n) h,rfl⟩
  intro hr z hz
  have hr' : 0 ≤ r := by
    let t : Set.Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
    have hs i := (mixedRows_faithful hx hτ t.2 i).isQuantumState
    exact hr (Set.mem_iUnion.mpr ⟨t,1,0,one_pos,
      exact_empty _ _ (fun i => (hs i).2) 1,by simp⟩)
  by_contra! h
  obtain ⟨a,b,ha,hb,f⟩ := mixed_source_slope hx hy hτ r hr' ⟨z,hz,h⟩
  obtain ⟨t,ht,v⟩ := ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).and f).exists
  exact hb.not_ge (hr (Set.mem_iUnion.mpr ⟨⟨t,ht⟩,a,b,ha,v,rfl⟩))

/-- The original source may be singular and may have repeated rows.
The supremum also accounts for infinite rates. -/
theorem mixed_source_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (hτ : IsFaithfulState τ) :
    asymptoticRateOf (plainBlocks X Y) =
      ⨆ t : Set.Ioo (0:ℝ) 1, asymptoticRateOf (plainBlocks (mixedRows X τ t) Y) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    ofReal_sup_eq_of_upper_eq (mixed_source_upper hx hy hτ),Set.image_iUnion,sSup_iUnion]
  apply iSup_congr
  intro t
  exact (rate_eq_blocks (plain_stable _ _ (fun i => (mixedRows_faithful hx hτ t.2 i).2)
    (fun i => (hy i).2))).symm

theorem weak_approx_iff_source_mix (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    WeakApprox X Y ↔ ∀ b ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      StrictGain (mixedRows X τ t) (mixedRows Y σ b) := by
  rw [weak_approx_iff_mix hx hy hσ]
  constructor
  · intro h b hb
    have v := strict_near_source hx (mixedRows_faithful hy hσ hb) hτ (h b hb)
    exact ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).and v).exists
  intro h b hb
  obtain ⟨t,ht,n,m,hn,hm,g⟩ := h b hb
  exact ⟨n,m,hn,hm,exact_trans (exact_power (mixedRows_exact hx hτ.isQuantumState ht) n) g⟩

end QuantumCommon
