import WeakPhysical
import WeakInfimum
import SupportRateCycle
import UniformMix

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open scoped ENNReal

def weakPlain (Z : Fin 2 → Sq I) (ρ σ : Sq G) : Prop :=
  WideTrace ρ σ (fun D [Fintype D] [DecidableEq D] Y =>
    EventuallyFloor (plainBlocks Z Y) 1)

def weakAux (Z : Fin 2 → Sq I) (ρ σ : Sq G) : Prop :=
  WideTrace ρ σ (fun D [Fintype D] [DecidableEq D] Y =>
    overlapBlocks Z Y 1 1)

def weakValue (Z : Fin 2 → Sq I) (ρ σ : Sq G) : ℝ≥0∞ :=
  ⨅ d : Set.Ioo (0:ℝ) 1, CatalystCenterPetz.asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ d.val))

theorem floor_mono_rate {F : ℕ → ℕ → Prop} (s : BlockStable F) {r t : ℝ}
    (e : EventuallyFloor F t) (h : r ≤ t) : EventuallyFloor F r := by
  obtain ⟨N,q⟩ := e
  exact ⟨N,fun n hn => s.down (q n hn)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))⟩

variable (hz : ∀ i, IsQuantumState (Z i))
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
include hz hr hs

theorem critical_inner : weakPlain Z ρ σ ↔ innerUnit Z ρ σ := by
  rw [weakPlain,wideTrace_floor hr hs,weak_floor_iff hr hs (corrects_all hr hs)]
  have s (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :=
    plain_stable Z (mixedTarget ρ σ d) (fun i => (hz i).2)
      (fun i => (mixed_state hr hs hd i).2)
  constructor
  · intro p d hd r _ lt
    exact floor_mono_rate (s d hd) (p d hd) lt.le
  intro q d hd
  obtain ⟨r,lt,e⟩ := mix_above hz hr hs q d hd
  exact floor_mono_rate (s d hd) e lt.le

theorem critical_value : weakPlain Z ρ σ ↔ 1 ≤ weakValue Z ρ σ :=
  (critical_inner hz hr hs).trans (weak_inf_iff hz hr hs).symm

theorem critical_strict :
    weakPlain Z ρ σ ↔ ∀ d : Set.Ioo (0:ℝ) 1,
      1 < CatalystCenterPetz.asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ d.val)) := by
  rw [critical_value hz hr hs]
  refine ⟨fun h => (weak_gt_iff hz hr hs).mpr
    (mix_above hz hr hs ((weak_inf_iff hz hr hs).mp h)),?_⟩
  exact fun h => le_iInf fun d => (h d).le

theorem critical_aux (e : weakPlain Z ρ σ) : weakAux Z ρ σ :=
  (wideTrace_overlap hr hs Z 1 1).mpr (weak_cycle_floor hz hs
    ((wideTrace_floor hr hs Z 1).mp e))

theorem critical_tests (hnz : Z 0 * Z 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    weakPlain Z ρ σ ↔ mixTests hz hr hs 1 := by
  rw [critical_inner hz hr hs]
  have : Nonempty G := by
    by_contra! e
    have a := hs.2
    simp [Matrix.trace] at a
  constructor
  · exact fun h d hd => phase_of_strict hz (mixed_state hr hs hd)
      (mixed_necessary hz hr hs hnz hd) zero_le_one (h d hd)
  · intro p d hd _
    exact rate_from_phase hz (mixed_state hr hs hd) hnz
      (mixed_overlap hr hs hd) h₀ h₁ (mixed_meet hr hs hd) (p d hd)

end ArcRates
#print axioms ArcRates.weakPlain
#print axioms ArcRates.weakAux
#print axioms ArcRates.weakValue
#print axioms ArcRates.floor_mono_rate
#print axioms ArcRates.critical_inner
#print axioms ArcRates.critical_value
#print axioms ArcRates.critical_strict
#print axioms ArcRates.critical_aux
#print axioms ArcRates.critical_tests
