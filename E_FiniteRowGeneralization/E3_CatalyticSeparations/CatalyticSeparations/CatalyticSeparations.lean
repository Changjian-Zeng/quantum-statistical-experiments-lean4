import SepRates
import SbTwin

namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

open CatalystCenterPetz

theorem common_positive {k : ℕ} (hk : 2 ≤ k) : CommonReturn (src k) (dst k false) := by
  let K : Fin 3 → Sq (Fin 2) := fun _ => center
  exact ⟨Fin 2, inferInstance, inferInstance, K, fun _ => center_state, fun _ _ => rfl,
    exact_kron (direct hk) (exact_id K)⟩

/-- For either sign, preparation of a returned auxiliary uses only two source copies. -/
theorem prepared_two {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : Fin 3 → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (src k i) 2) K ∧
      Exact (fun i => src k i ⊗ₖ K i) (fun i => dst k b i ⊗ₖ K i) :=
  cycleTwo (src_state hk) (dst_state hk b) (all_lengths hk b 2 le_rfl)

/-- All three rows are distinct. The sign changes neither rate, any individual
spectrum or support, nor any compression to the kernel of the target anchor.
It does change exact single-copy return with common auxiliary support. -/
theorem high_rate_separation (k : ℕ) (hk : 2 ≤ k) :
    (∀ i, IsQuantumState (src k i)) ∧ Function.Injective (src k) ∧
    (∀ i, (dst k false i).charpoly = (dst k true i).charpoly ∧
      LinearMap.range (dst k false i).mulVecLin = LinearMap.range (dst k true i).mulVecLin ∧
      Q * dst k false i * Q = Q * dst k true i * Q) ∧
    (∀ b, (∀ i, IsQuantumState (dst k b i)) ∧ Function.Injective (dst k b) ∧
      asymptoticRateOf (plainBlocks (src k) (dst k b)) = (k : ℝ≥0∞) ∧
      freeRate (src k) (dst k b) = (k : ℝ≥0∞) ∧
      plainBlocks (src k) (dst k b) 2 (2*k) ∧
      (∀ n ≥ 2, plainBlocks (src k) (dst k b) n n) ∧
      ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : Fin 3 → Sq G),
        (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (src k i) 2) K ∧
        Exact (fun i => src k i ⊗ₖ K i) (fun i => dst k b i ⊗ₖ K i)) ∧
    Exact (src k) (dst k false) ∧ CommonReturn (src k) (dst k false) ∧
    ¬ CommonReturn (src k) (dst k true) := by
  exact ⟨src_state hk, src_injective hk,
    fun i => ⟨twin_charpoly k i, twin_range hk i, twin_cap k i⟩,
    fun b => ⟨dst_state hk b, dst_injective hk b, (rates hk b).1, (rates hk b).2,
      two_to_many hk b, all_lengths hk b, prepared_two hk b⟩,
    direct hk, common_positive hk, no_common hk⟩

end CatSep
