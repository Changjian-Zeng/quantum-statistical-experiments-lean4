import PhaseRateOrder
import MixedTargets
import WeakCorrect
import ArcOptimum

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i))
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)

def preRates (Z : Fin 2 → Sq I) (ρ σ : Sq G) : Set ℝ :=
  {r | 0 ≤ r ∧ PreWeak ρ σ (fun Y => EventuallyFloor (plainBlocks Z Y) r)}

def mixTests (hz : ∀ i, IsQuantumState (Z i)) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) (R : ℝ) : Prop :=
  ∀ d, ∀ hd : d ∈ Set.Ioo (0 : ℝ) 1, PhaseBound hz (mixed_state hr hs hd) R

variable (hnz : Z 0 * Z 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)

include hz hr hs hnz

theorem mixed_necessary (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    PhaseNecessary hz (mixed_state hr hs hd) :=
  ArcOrder.phase_required hz (mixed_state hr hs hd) hnz
    (mixed_overlap hr hs hd) (mixed_meet hr hs hd)

theorem pre_bound (hc : Corrects ρ σ) (e : R ∈ preRates Z ρ σ) :
    mixTests hz hr hs R := by
  intro d hd
  exact ArcOrder.phase_at_floor hz (mixed_state hr hs hd) hnz
    (mixed_overlap hr hs hd) (mixed_meet hr hs hd) e.1
    ((weak_floor_iff hr hs hc Z R).mp e.2 d hd)

include h₀ h₁

theorem pre_below (h : mixTests hz hr hs R) {r : ℝ} (nn : 0 ≤ r) (lt : r < R) :
    r ∈ preRates Z ρ σ := by
  have : Nonempty G := by
    by_contra! e
    have a := hs.2
    simp [Matrix.trace] at a
  refine ⟨nn,?_⟩
  intro U hu
  have e : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨d,hd,mem⟩ := (e.and ((firstMix_limit ρ σ).eventually hu)).exists
  exact ⟨_,mem,firstMix_state hr hs hd,rate_from_phase hz (mixed_state hr hs hd) hnz
    (mixed_overlap hr hs hd) h₀ h₁ (mixed_meet hr hs hd) (h d hd) nn lt⟩

theorem pre_strict (hc : Corrects ρ σ) (nn : 0 ≤ R) :
    (∀ r : ℝ, 0 ≤ r → r < R → r ∈ preRates Z ρ σ) ↔ mixTests hz hr hs R := by
  refine ⟨fun p d hd => ?_,fun h _ => pre_below hz hr hs hnz h₀ h₁ h⟩
  apply phase_of_strict hz (mixed_state hr hs hd) (mixed_necessary hz hr hs hnz hd) nn
  intro r a b
  exact (weak_floor_iff hr hs hc Z r).mp (p r a b).2 d hd

theorem pre_faithful (f : σ.PosDef) (nn : 0 ≤ R) :
    (∀ r : ℝ, 0 ≤ r → r < R → r ∈ preRates Z ρ σ) ↔ mixTests hz hr hs R :=
  pre_strict hz hr hs hnz h₀ h₁ (corrects_faithful hr hs f) nn

end ArcRates
#print axioms ArcRates.preRates
#print axioms ArcRates.mixTests
#print axioms ArcRates.mixed_necessary
#print axioms ArcRates.pre_bound
#print axioms ArcRates.pre_below
#print axioms ArcRates.pre_strict
#print axioms ArcRates.pre_faithful
