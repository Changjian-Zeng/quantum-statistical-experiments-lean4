import WeakSource
import CriticalMix

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert CatalystCenterPetz
open scoped ENNReal
set_option maxHeartbeats 1600000
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {ρ σ : Sq G} {Z : Fin 2 → Sq I} {a b : ℝ}

theorem source_rate_le (hz : ∀ i, IsQuantumState (Z i))
    {Y : Fin 2 → Sq G} (hy : ∀ i, IsQuantumState (Y i))
    (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    asymptoticRateOf (plainBlocks (mixedTarget (Z 0) (Z 1) a) Y) ≤
      asymptoticRateOf (plainBlocks Z Y) := by
  rw [rate_eq_blocks (plain_stable _ _ (fun i => (mixed_state (hz 0) (hz 1) ha i).2)
    (fun i => (hy i).2)),rate_eq_blocks (plain_stable _ _ (fun i => (hz i).2) (fun i => (hy i).2))]
  apply sSup_le
  rintro _ ⟨r,⟨n,m,hn,p,e⟩,rfl⟩
  exact le_sSup ⟨r,⟨n,m,hn,mean_plain_transport (source_mix hz ha) p (exact_id Y),e⟩,rfl⟩

theorem source_rate_sup (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (lt : a < b) :
    asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ a)) ≤
      ⨆ e : Set.Ioo (0:ℝ) 1, asymptoticRateOf
        (plainBlocks (mixedTarget (Z 0) (Z 1) e.val) (mixedTarget ρ σ b)) := by
  rw [rate_eq_blocks (plain_stable _ _ (fun i => (hz i).2) (fun i => (mixed_state hr hs ha i).2))]
  apply sSup_le
  rintro _ ⟨r,⟨n,m,hn,p,e⟩,rfl⟩
  obtain ⟨d,hd,q⟩ := source_block hz hr hs ha hb lt p
  refine le_iSup_of_le (⟨d,hd⟩ : Set.Ioo (0:ℝ) 1) ?_
  rw [rate_eq_blocks (plain_stable _ _ (fun i => (mixed_state (hz 0) (hz 1) hd i).2)
    (fun i => (mixed_state hr hs hb i).2))]
  exact le_sSup ⟨r,⟨n,m,hn,q,e⟩,rfl⟩

theorem weak_value_nested (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) :
    weakValue Z ρ σ = ⨅ d : Set.Ioo (0:ℝ) 1, ⨆ e : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks (mixedTarget (Z 0) (Z 1) e.val) (mixedTarget ρ σ d.val)) := by
  unfold weakValue
  apply le_antisymm
  · refine le_iInf fun d => ?_
    obtain ⟨a,pa,l⟩ := exists_between d.property.1
    have ha : a ∈ Set.Ioo (0:ℝ) 1 := ⟨pa,l.trans d.property.2⟩
    exact iInf_le_of_le (⟨a,ha⟩ : Set.Ioo (0:ℝ) 1)
      (source_rate_sup hz hr hs ha d.property l)
  · exact le_iInf fun d => iInf_le_of_le d (iSup_le fun e =>
      source_rate_le hz (mixed_state hr hs d.property) e.property)

end ArcRates
#print axioms ArcRates.source_rate_le
#print axioms ArcRates.source_rate_sup
#print axioms ArcRates.weak_value_nested
