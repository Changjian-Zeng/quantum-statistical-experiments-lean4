import TargetTransport
import Rates

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I} {σ : Sq J}

theorem threshold_rate_one (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    AtLeastOne X Y ↔ 1 ≤ asymptoticRateOf (plainBlocks X Y) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  exact (StateMixtures.one_le_real_sup_iff _).symm

theorem strict_gain_one_step (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    StrictGain X Y ↔ ∃ n, 0 < n ∧ plainBlocks X Y n (n+1) := by
  constructor
  · rintro ⟨n,m,hn,hm,g⟩
    exact ⟨n,hn,(plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)).down g hm⟩
  rintro ⟨n,hn,g⟩
  exact ⟨n,n+1,hn,Nat.lt_succ_self _,g⟩

theorem strict_gain_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    StrictGain X Y ↔ 1 < asymptoticRateOf (plainBlocks X Y) := by
  have t := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  rw [strict_gain_one_step hx hy,rate_eq_blocks t]
  exact (StateMixtures.gain_block (plainBlocks X Y) (fun _ _ _ h e => t.down h e)).symm

variable [Fintype ι] [Nonempty ι] [Nonempty J]

theorem weak_iff_steps (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    WeakApprox X Y ↔ ∀ b : Set.Ioo (0:ℝ) 1, ∃ t : Set.Ioo (0:ℝ) 1,
      ∃ n, 0 < n ∧ plainBlocks (mixedRows X τ t) (mixedRows Y σ b) n (n+1) := by
  rw [weak_approx_iff_source_mix hx hy hτ hσ]
  have g (t b : Set.Ioo (0:ℝ) 1) := strict_gain_one_step
    (fun i => (mixedRows_faithful hx hτ t.2 i).isQuantumState)
    (fun i => (mixedRows_faithful hy hσ b.2 i).isQuantumState)
  constructor
  · intro h b
    obtain ⟨t,ht,z⟩ := h b b.2
    exact ⟨⟨t,ht⟩,(g ⟨t,ht⟩ b).mp z⟩
  intro h b hb
  obtain ⟨t,z⟩ := h ⟨b,hb⟩
  exact ⟨t,t.2,(g t ⟨b,hb⟩).mpr z⟩

omit [Nonempty ι] [Nonempty J] in
theorem weak_iff_target_rates (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsFaithfulState σ) :
    WeakApprox X Y ↔ 1 ≤ ⨅ b : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks X (mixedRows Y σ b)) := by
  have hz (b : Set.Ioo (0:ℝ) 1) i := (mixedRows_faithful hy hσ b.2 i).isQuantumState
  rw [le_iInf_iff]
  constructor
  · intro h b
    exact ((strict_gain_rate hx (hz b)).mp ((weak_approx_iff_mix hx hy hσ).mp h b b.2)).le
  intro h
  apply free_near_at_least_one_to_weak hx hσ
  apply (free_near_iff_frequently X Y _).mpr
  apply (mixedRows_limit Y σ).frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with b hb
  exact ⟨hz ⟨b,hb⟩,(threshold_rate_one hx (hz ⟨b,hb⟩)).mpr (h ⟨b,hb⟩)⟩

def interiorRate (X : ι → Sq I) (Y : ι → Sq J) (τ : Sq I) (σ : Sq J) : ℝ≥0∞ :=
  ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
    asymptoticRateOf (plainBlocks (mixedRows X τ t) (mixedRows Y σ b))

theorem interior_rate_target (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    interiorRate X Y τ σ = ⨅ b : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks X (mixedRows Y σ b)) := by
  apply iInf_congr
  exact fun b => (mixed_source_rate hx (mixedRows_faithful hy hσ b.2) hτ).symm

theorem weak_iff_interior (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    WeakApprox X Y ↔ 1 ≤ interiorRate X Y τ σ := by
  rw [interior_rate_target hx hy hτ hσ,weak_iff_target_rates hx hy hσ]

end QuantumCommon
