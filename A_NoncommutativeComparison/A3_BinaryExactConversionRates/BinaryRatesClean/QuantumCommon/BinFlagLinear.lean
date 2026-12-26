import QuantumCommon.BinFlagPower

/-! Exact integer ratios for every block length on a fixed pair of qubits. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1500000

/-- Choose the smaller root giving an exact power of two as the largest
coefficient of the common pure state dominated by the faithful target. -/
def binFlagTuned (k : ℕ) : ℝ := (1 - Real.sqrt (1 - 2 * binFlagScale k)) / 2

theorem binFlagTuned_spec (k : ℕ) :
    0 < binFlagTuned k ∧ binFlagTuned k < 1/2 ∧
      2 * binFlagTuned k * (1-binFlagTuned k) = (1/2:ℝ)^(k+2) := by
  obtain ⟨ha,hb⟩ := binFlagScale_range k
  have he : 0 < 1 - 2 * binFlagScale k := by linarith
  have hs := Real.sq_sqrt he.le
  have hp := Real.sqrt_pos.mpr he
  have hu : Real.sqrt (1 - 2 * binFlagScale k) < 1 := by
    nlinarith only [hs,ha,hp]
  unfold binFlagTuned
  refine ⟨by linarith, by linarith, ?_⟩
  change _ = binFlagScale k
  linarith only [hs]

theorem binFlag_half_order (p m : ℕ) : (1/2:ℝ)^p ≤ (1/2:ℝ)^m ↔ m ≤ p := by
  constructor
  · intro h
    by_contra! hl
    have hs : (1/2:ℝ)^m ≤ (1/2:ℝ)^(p+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at hs
    linarith only [h,hs,show 0 < (1/2:ℝ)^p by positivity]
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)

theorem binFlagQubit_fixed_power {L : Type} [Fintype L] [DecidableEq L]
    (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) (C : Fin 2 → Sq L)
    (hc : ∀ i, IsQuantumState (C i)) (hp : 0 < binMiss (C 0) (C 1)) (p m : ℕ) :
    fixedBlocks ![binFlagQubit (t/2),binFlagPlus] ![binFlagQubit t,binFlagPlus] C p m ↔
      m ≤ p := by
  constructor
  · intro h
    have hv (s : ℝ) (hs : 0 < s) (hv : s < 1) :
        ∀ i, IsQuantumState (![binFlagQubit s,binFlagPlus] i) := by
      intro i
      fin_cases i
      · exact binFlagQubit_valid hs hv
      · exact binFlagPlus_state
    have hh := binMiss_fixed (hv (t/2) (by positivity) (by linarith))
      (hv t ht (by linarith)) hc hp h
    change binMiss (binFlagQubit (t/2)) binFlagPlus ^ p ≤
      binMiss (binFlagQubit t) binFlagPlus ^ m at hh
    rwa [binFlagQubit_miss, binFlagQubit_miss, binFlag_half_order] at hh
  · intro h
    exact exact_kron ((binFlagQubit_direct_power t ht hu p m).mpr h) (exact_id C)

/-- For each integer ratio k+2 the same qubit pair works at every block
length. Returning any independent auxiliary with positive miss probability
preserves the direct minimum. The classical alphabet may have any finite size. -/
theorem binFlag_integer (k : ℕ) :
    let t := binFlagTuned k
    let X := binFlagQubit (t/2)
    let Y := binFlagQubit t
    let Z := binFlagPlus
    State X ∧ State Y ∧ IsQuantumState Z ∧ X ≠ Y ∧ ¬ Exact ![Y,Z] ![X,Z] ∧
    LinearMap.range Z.mulVecLin < LinearMap.range X.mulVecLin ∧
    LinearMap.range Z.mulVecLin < LinearMap.range Y.mulVecLin ∧
    (∀ p m : ℕ, plainBlocks ![X,Z] ![Y,Z] p m ↔ m ≤ p) ∧
    (∀ (L : Type) [Fintype L] [DecidableEq L] (C : Fin 2 → Sq L),
      (∀ i, IsQuantumState (C i)) → 0 < binMiss (C 0) (C 1) →
      ∀ p m : ℕ, fixedBlocks ![X,Z] ![Y,Z] C p m ↔ m ≤ p) ∧
    (∀ p m : ℕ, (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) (fun i => tensorPowerMat (![Y,Z] i) m)) ↔
      (k+2)*m ≤ p) := by
  intro t X Y Z
  obtain ⟨ht,hu,he⟩ := binFlagTuned_spec k
  have ht' : 0 < t/2 := div_pos ht (by norm_num)
  have hu' : t/2 < 1 := by unfold t; linarith
  have hu₁ : t < 1 := by unfold t; linarith
  have hr : ¬ Exact ![Y,Z] ![X,Z] := binFlagQubit_irreversible ht hu.le
  refine ⟨binFlagQubit_state ht' hu', binFlagQubit_state ht hu₁, binFlagPlus_state, ?_,
    hr, binFlagQubit_support ht' hu', binFlagQubit_support ht hu₁,
    binFlagQubit_direct_power _ ht hu.le,
    fun _ _ _ C => binFlagQubit_fixed_power _ ht hu.le C, ?_⟩
  · intro h
    apply hr
    rw [h]
    exact exact_id _
  · intro p m
    refine (binFlagQubit_classical_power _ ht hu.le p m).trans ?_
    rw [he, ← pow_mul, binFlag_half_order]

end QuantumCommon
