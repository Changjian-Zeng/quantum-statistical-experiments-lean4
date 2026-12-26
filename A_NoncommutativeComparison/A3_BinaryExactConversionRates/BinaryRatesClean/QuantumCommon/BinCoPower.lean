import QuantumCommon.BinCo
import QuantumCommon.BinPPT
import QuantumCommon.BinFlagLinear

/-! Pure target anchors give identical feasibility regions for finite
classical intermediaries and channels that remain completely positive
after input transposition. Both block lengths may be zero. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

set_option maxHeartbeats 1100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X Z : Sq I} {Y : Sq G} {u : G → ℂ}

theorem binCo_power (p m : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hy : IsQuantumState Y) (hu : star u ⬝ᵥ u = 1) :
    binPPT (tensorPowerMat X p) (tensorPowerMat Z p)
      (tensorPowerMat Y m) (tensorPowerMat (vecProj u) m) ↔
    (tensorPowerMat Y m - ((binMiss X Z ^ p : ℝ):ℂ) •
      tensorPowerMat (vecProj u) m).PosSemidef := by
  refine ⟨?_, binCo_sufficient p m hx hz hy hu⟩
  intro h
  have hw : star (wordVec u m) ⬝ᵥ wordVec u m = 1 := by
    rw [wordVec_dot,hu,one_pow]
  rw [binStart_word] at h ⊢
  have hr := binPPT_necessary (tensorPowerMat_isQuantumState hx p)
    (tensorPowerMat_isQuantumState hz p) hw h
  rwa [binMiss_word hx] at hr

theorem binCo_equiv (p m : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hy : IsQuantumState Y) (hu : star u ⬝ᵥ u = 1) :
    binPPT (tensorPowerMat X p) (tensorPowerMat Z p)
      (tensorPowerMat Y m) (tensorPowerMat (vecProj u) m) ↔
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) (fun i => tensorPowerMat (![Y,vecProj u] i) m)) :=
  (binCo_power p m hx hz hy hu).trans (binStart_general_power p m hx hz hy hu).symm

theorem binCo_integer (k p m : ℕ) :
    let t := binFlagTuned k
    let X := binFlagQubit (t/2)
    let Y := binFlagQubit t
    let Z := binFlagPlus
    binPPT (tensorPowerMat X p) (tensorPowerMat Z p)
      (tensorPowerMat Y m) (tensorPowerMat Z m) ↔ (k+2)*m ≤ p := by
  intro t X Y Z
  obtain ⟨ht,hu,he⟩ := binFlagTuned_spec k
  have hx : IsQuantumState X :=
    binFlagQubit_valid (div_pos ht (by norm_num)) (by linarith)
  have hy : IsQuantumState Y := binFlagQubit_valid ht (by linarith)
  refine (binCo_equiv p m hx binFlagPlus_state hy (binAnchor_unit 1)).trans ?_
  refine (binFlagQubit_classical_power _ ht hu.le p m).trans ?_
  rw [he, ← pow_mul, binFlag_half_order]

end QuantumCommon
