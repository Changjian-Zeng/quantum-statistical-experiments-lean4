import QuantumCommon.BinFlagQubit
import QuantumCommon.BinStartGeneral

/-! The ordinary cost is one copy. The minimum cost through any finite
classical alphabet can be prescribed independently of the qubit dimension. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1300000

def binFlagScale (k : ℕ) : ℝ := (1/2:ℝ)^(k+2)

theorem binFlagScale_range (k : ℕ) :
    0 < binFlagScale k ∧ binFlagScale k < 1/2 := by
  unfold binFlagScale
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < _ := by norm_num

theorem binFlagScale_count (k p : ℕ) :
    (1/2:ℝ)^p ≤ 2 * binFlagScale k * (1-binFlagScale k) ↔ k+2 ≤ p := by
  obtain ⟨ht,hu⟩ := binFlagScale_range k
  constructor
  · intro h
    by_contra hlt
    have he : 2 * binFlagScale k = (1/2:ℝ)^(k+1) := by
      rw [binFlagScale,pow_succ _ (k+1)]
      ring
    have hl : (1/2:ℝ)^(k+1) ≤ (1/2:ℝ)^p :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [← he] at hl
    linarith only [hl,h,sq_pos_of_pos ht]
  · intro hp
    have hl : (1/2:ℝ)^p ≤ binFlagScale k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    linarith only [hl, mul_lt_mul_of_pos_left hu ht]

theorem binFlagQubit_ordinary (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) (p : ℕ) :
    Exact (fun i : Fin 2 => tensorPowerMat (![binFlagQubit (t/2),binFlagPlus] i) p)
      ![binFlagQubit t,binFlagPlus] ↔ 1 ≤ p := by
  constructor
  · rintro ⟨T,hT⟩
    by_contra h
    have he : p = 0 := by omega
    subst p
    have h₀ : T.apply (tensorPowerMat (binFlagQubit (t/2)) 0) = binFlagQubit t := hT 0
    have h₁ : T.apply (tensorPowerMat binFlagPlus 0) = binFlagPlus := hT 1
    have hx : tensorPowerMat (binFlagQubit (t/2)) 0 = tensorPowerMat binFlagPlus 0 := by
      ext a b : 1
      simp [tensorPowerMat_apply]
    rw [hx,h₁] at h₀
    have hz := congrArg (fun A : Sq (Fin 2) => A 0 1) h₀
    norm_num [binFlagPlus_entries,binFlagQubit,realDiag] at hz
  · intro hp
    let X := ![binFlagQubit (t/2),binFlagPlus]
    have hx : ∀ i, (X i).trace = 1 := by
      intro i
      fin_cases i
      · exact (binFlagQubit_state (t := t/2) (by positivity) (by linarith)).2
      · exact binFlagPlus_state.2
    exact exact_trans (discard_power X hx hp)
      (exact_trans (single_copy_out X) (binFlagQubit_direct ht hu))

theorem binFlagQubit_classical (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) (p : ℕ) :
    (∃ m : ℕ, ∃ w : Fin 2 → Fin m → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![binFlagQubit (t/2),binFlagPlus] i) p)
        (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) ![binFlagQubit t,binFlagPlus]) ↔
    (1/2:ℝ)^p ≤ 2*t*(1-t) := by
  have hx := binFlagQubit_valid (t := t/2) (by positivity) (by linarith)
  have hy := binFlagQubit_valid ht (by linarith)
  refine (binStart_general p hx binFlagPlus_state hy (binAnchor_unit 1)).trans ?_
  rw [binFlagQubit_miss]
  exact binFlagQubit_rank ht (by linarith) _

theorem binFlagQubit_irreversible {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    ¬ Exact ![binFlagQubit t,binFlagPlus] ![binFlagQubit (t/2),binFlagPlus] := by
  rintro ⟨T,hT⟩
  have h₀ : T.apply (binFlagQubit t) = binFlagQubit (t/2) := hT 0
  have h₁ : T.apply binFlagPlus = binFlagPlus := hT 1
  have hp := T.apply_posSemidef ((binFlagQubit_rank ht (by linarith) _).mpr le_rfl)
  rw [CPTPMap.apply_sub, CPTPMap.apply_smul, h₀, h₁] at hp
  have h := (binFlagQubit_rank (t := t/2) (by positivity) (by linarith) _).mp hp
  linarith only [h, mul_le_mul_of_nonneg_right hu ht.le, ht]

/-- The second row is the same pure state on both sides. The two faithful
first rows differ. The direct and classical minima are exact for every k. -/
theorem binFlag_unbounded (k : ℕ) :
    let X := binFlagQubit (binFlagScale k / 2)
    let Y := binFlagQubit (binFlagScale k)
    let Z := binFlagPlus
    State X ∧ State Y ∧ IsQuantumState Z ∧ X ≠ Y ∧ ¬ Exact ![Y,Z] ![X,Z] ∧
    LinearMap.range Z.mulVecLin < LinearMap.range X.mulVecLin ∧
    LinearMap.range Z.mulVecLin < LinearMap.range Y.mulVecLin ∧
    (∀ p : ℕ, Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) ![Y,Z] ↔ 1 ≤ p) ∧
    (∀ p : ℕ, (∃ m : ℕ, ∃ w : Fin 2 → Fin m → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) ![Y,Z]) ↔ k+2 ≤ p) := by
  intro X Y Z
  obtain ⟨ht,hu⟩ := binFlagScale_range k
  have ht' : 0 < binFlagScale k / 2 := by positivity
  have hu' : binFlagScale k / 2 < 1 := by linarith
  have hu₁ : binFlagScale k < 1 := by linarith
  refine ⟨binFlagQubit_state ht' hu', binFlagQubit_state ht hu₁, binFlagPlus_state, ?_,
    binFlagQubit_irreversible ht hu.le,
    binFlagQubit_support ht' hu', binFlagQubit_support ht hu₁,
    binFlagQubit_ordinary _ ht hu.le,
    fun p => (binFlagQubit_classical _ ht hu.le p).trans (binFlagScale_count k p)⟩
  intro he
  have h := congrArg (fun A : Sq (Fin 2) => (A 1 1).re) he
  simp [X,Y,binFlagQubit,realDiag] at h
  linarith

end QuantumCommon
