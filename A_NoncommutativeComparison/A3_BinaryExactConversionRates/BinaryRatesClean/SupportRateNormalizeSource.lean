import MixedTargets
import WeakAll

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {T S : Sq G} {n : ℕ} {d : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem source_power_cont (n : ℕ) : Continuous (fun A : Sq I => tensorPowerMat A n) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun A : Sq I => ∏ k : Fin n, A (i k) (j k))
  apply continuous_finsetProd
  intro k _
  exact (show Continuous (fun A : Sq I => A) from continuous_id).matrix_elem (i k) (j k)

theorem source_eventually (hz : ∀ i, IsQuantumState (Z i))
    (ht : IsQuantumState T) (hs : IsQuantumState S)
    (p : Exact (fun i => tensorPowerMat (Z i) n) (binaryRows T S))
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Exact (fun i => tensorPowerMat (mixedTarget (Z 0) (Z 1) e i) n)
      (binaryRows (firstMix T S d) S) := by
  obtain ⟨Φ, hΦ⟩ := p
  have c : Continuous (fun A : Sq I => Φ.apply (tensorPowerMat A n)) :=
    Φ.toLinearMap.continuous_of_finiteDimensional.comp (source_power_cont n)
  have h0 : Φ.apply (tensorPowerMat (Z 0) n) = T := hΦ 0
  have lim : Tendsto (fun e => Φ.apply (tensorPowerMat (firstMix (Z 0) (Z 1) e) n))
      (𝓝[>] (0 : ℝ)) (𝓝 T) := by
    rw [← h0]
    exact (c.tendsto _).comp (firstMix_limit (Z 0) (Z 1))
  have pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [pos, lim.eventually (corrects_all ht hs d hd)] with e he f
  refine exact_trans ?_ (f (Φ.apply_isQuantumState
    (tensorPowerMat_isQuantumState (firstMix_state (hz 0) (hz 1) he) n)))
  refine ⟨Φ, ?_⟩
  intro i
  fin_cases i
  · rfl
  · exact hΦ 1

theorem source_cont (hz : ∀ i, IsQuantumState (Z i))
    (ht : IsQuantumState T) (hs : IsQuantumState S)
    (p : Exact (fun i => tensorPowerMat (Z i) n) (binaryRows T S))
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ e ∈ Set.Ioo (0 : ℝ) 1, Exact (fun i => tensorPowerMat (mixedTarget (Z 0) (Z 1) e i) n)
      (binaryRows (firstMix T S d) S) :=
  ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (source_eventually hz ht hs p hd)).exists

end ArcRates
#print axioms ArcRates.source_power_cont
#print axioms ArcRates.source_eventually
#print axioms ArcRates.source_cont
