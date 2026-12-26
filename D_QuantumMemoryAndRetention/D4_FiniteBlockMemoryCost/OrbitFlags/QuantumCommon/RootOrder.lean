import QuantumCommon.CommonRoot
import QuantumCommon.RootPowers
import QuantumCommon.ParallelData
import QuantumCommon.PerfectBridge
import QuantumCommon.OutputLaw

/-! The operational root is defined from the common mass. Its value on
faithful density matrices is independent of congruence coordinates. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Filter
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B V : Sq I} {d : I → ℝ} {C D : Sq J}

def commonRoot (A B : Sq I) : ℝ :=
  limUnder atTop (fun n : ℕ => (maximalMass A B n) ^ (1/(n:ℝ)))

theorem root_evaluation (ha : State A) (hb : State B) (hv : IsUnit V)
    (hd : ∀ i, 0 < d i) (ea : A = V * Vᴴ)
    (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, commonRoot A B = pressure (colMass V) d s ∧
      ∀ t, commonRoot A B ≤ pressure (colMass V) d t := by
  obtain ⟨s,hs,hmin,_,ht⟩ := common_root_in_coordinates ha.1 hb.1 ha.2 hb.2 hv hd ea eb
  have he : commonRoot A B = pressure (colMass V) d s := ht.limUnder_eq
  exact ⟨s,hs,he,fun t => he.trans_le (hmin t)⟩

theorem commonRoot_limit (ha : State A) (hb : State B) :
    0 < commonRoot A B ∧
    Tendsto (fun n : ℕ => (maximalMass A B n) ^ (1/(n:ℝ))) atTop (nhds (commonRoot A B)) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  obtain ⟨s,_,_,hp,ht⟩ := common_root_in_coordinates ha.1 hb.1 ha.2 hb.2 hv hd ea eb
  rw [show commonRoot A B = pressure (colMass V) d s from ht.limUnder_eq]
  exact ⟨hp,ht⟩

theorem maximalMass_nonneg (ha : State A) (hb : State B) (n : ℕ) :
    0 ≤ maximalMass A B n := by
  have h := common_trace_sandwich (tpow_pd ha.1 n) (tpow_pd hb.1 n)
  exact (Complex.nonneg_iff.mp
    ((parallel_common (tpow_pd ha.1 n) (tpow_pd hb.1 n)).1.trace_nonneg)).1.trans h.1

theorem maximalMass_mono (ha : State A) (hb : State B) {n m : ℕ}
    (h : plainBlocks (binaryRows A B) (binaryRows C D) n m) :
    maximalMass A B n ≤ maximalMass C D m := by
  obtain ⟨T, ht, h₀, h₁⟩ := (perfect_iff_plain _ _ _ _ _ _).mpr h
  apply common_sup_mono (tpow_psd ha.1.posSemidef n) (tpow_psd hb.1.posSemidef n)
  exact ⟨positiveOfCert _ ht.1, (binary_joint_iff T _ _ _ _).mpr ⟨h₀,h₁⟩⟩

theorem binary_stable (ha : State A) (hb : State B) (hc : State C) (hd : State D) :
    BlockStable (plainBlocks (binaryRows A B) (binaryRows C D)) := by
  apply plain_stable
  · exact fun i => ((binary_faithful_iff _ _).mpr ⟨ha,hb⟩ i).2
  · exact fun i => ((binary_faithful_iff _ _).mpr ⟨hc,hd⟩ i).2

theorem root_block_order (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : plainBlocks (binaryRows A B) (binaryRows C D) n m) :
    commonRoot A B ^ n ≤ commonRoot C D ^ m := by
  apply root_order (maximalMass_nonneg ha hb) (maximalMass_nonneg hc hd)
    (commonRoot_limit ha hb).2 (commonRoot_limit hc hd).2 hn hm
  exact fun k => maximalMass_mono ha hb (repeat_block (binary_stable ha hb hc hd) h k)

end QuantumCommon
