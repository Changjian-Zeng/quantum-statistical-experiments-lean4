import WeakReset
import PhaseRateReset
import SupportRateNormalizeSource

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {ρ σ : Sq G} {Z : Fin 2 → Sq I} {a b : ℝ} {n m : ℕ}

theorem source_mix (hz : ∀ i, IsQuantumState (Z i)) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Exact Z (mixedTarget (Z 0) (Z 1) a) := by
  obtain ⟨T,t⟩ := constant_state_channel I _ (hz 1)
  obtain ⟨M,p⟩ := emit_mix (CPTPMap.id I) T (sub_nonneg.mpr ha.2.le) ha.1.le
    (sub_add_cancel _ _)
  refine ⟨M,fun i => ?_⟩
  rw [p,CPTPMap.id_apply,t,(hz i).2,one_smul]
  fin_cases i
  · rfl
  · change (1-a) • Z 1 + a • Z 1 = Z 1
    rw [← add_smul,sub_add_cancel,one_smul]

omit [Fintype G] [DecidableEq G] in
theorem power_pair (ρ σ : Sq G) (n : ℕ) :
    (fun i => tensorPowerMat (binaryRows ρ σ i) n) =
      binaryRows (tensorPowerMat ρ n) (tensorPowerMat σ n) := by
  funext i
  fin_cases i <;> rfl

theorem source_block_near (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (lt : a < b) (p : plainBlocks Z (mixedTarget ρ σ a) n m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      plainBlocks (mixedTarget (Z 0) (Z 1) e) (mixedTarget ρ σ b) n m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with e he
    exact (plain_stable _ _ (fun i => (mixed_state (hz 0) (hz 1) he i).2)
      (fun i => (mixed_state hr hs hb i).2)).empty n
  obtain ⟨d,hd,w⟩ := mix_twice ρ σ ha hb lt
  have h : d^m ∈ Set.Ioo (0:ℝ) 1 := ⟨pow_pos hd.1 _,pow_lt_one₀ hd.1.le hd.2 hm.ne'⟩
  have ht := firstMix_state hr hs ha
  have f := reset_finish ht hs
    (tensorPowerMat_isQuantumState (firstMix_state ht hs hd) m) _ (emit_reset ht hs hd hm)
  rw [w] at f
  rw [plainBlocks,mixedTarget,power_pair] at p
  filter_upwards [source_eventually hz (tensorPowerMat_isQuantumState ht m)
    (tensorPowerMat_isQuantumState hs m) p h] with e q
  change Exact (fun i => tensorPowerMat (mixedTarget (Z 0) (Z 1) e i) n)
    (fun i => tensorPowerMat (binaryRows (firstMix ρ σ b) σ i) m)
  rw [power_pair]
  exact exact_trans q f

theorem source_block (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (lt : a < b) (p : plainBlocks Z (mixedTarget ρ σ a) n m) :
    ∃ e ∈ Set.Ioo (0:ℝ) 1,
      plainBlocks (mixedTarget (Z 0) (Z 1) e) (mixedTarget ρ σ b) n m :=
  ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (source_block_near hz hr hs ha hb lt p)).exists

end ArcRates
#print axioms ArcRates.source_mix
#print axioms ArcRates.power_pair
#print axioms ArcRates.source_block_near
#print axioms ArcRates.source_block
