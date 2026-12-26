import NestRateGauge
import NestRateMix
import NestStrictBoundary
import WeakMinimax

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

theorem experiment : Process R := ⟨refl,trans,join,drop⟩

theorem physical :
    asymptoticRateOf (plainBlocks X Y) = span R (pack hx) (pack hy) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_,⟨n,m,h,p,rfl⟩,rfl⟩
    exact ratio h ((blocks hx hy n m).mpr p)
  · exact iSup_le fun n => iSup_le fun h => iSup_le fun m => iSup_le fun p =>
      le_sSup ⟨_,⟨n,m,h,(blocks hx hy n m).mp p,rfl⟩, rfl⟩

theorem exact_spectrum (hr : 0 < r) :
    ENNReal.ofReal r ≤ asymptoticRateOf (plainBlocks X Y) ↔
    ∀ f : M → ℝ≥0∞, Gauge R f → ENNReal.ofReal r * f (pack hy) ≤ f (pack hx) := by
  rw [physical hx hy,all_exact experiment _ _ hr]

theorem domain_pair : pack hy ∈ experiment.domain (pack hx) ↔ PairTests X Y := by
  constructor
  · rintro ⟨n,h⟩
    have e : R ((n+1) • pack hx) (1 • pack hy) := by
      rw [succ_nsmul,one_smul]
      simpa using join h (drop (pack hx))
    by_contra f
    have a := (pair_failed hx hy f).2.1
    rw [physical hx hy] at a
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1:ℕ)/(↑(n+1:ℕ):ℝ))).not_ge
      ((ratio (Nat.succ_pos n) e).trans a.le)
  · intro p
    apply positive_supply _ experiment
    rw [← physical hx hy]
    exact pos_iff_ne_zero.mpr (fun e => (rate_zero_iff hx hy).mp e p)

def half : D := ⟨1/2, by constructor <;> norm_num⟩

abbrev Family (x : M) := experiment.Spectrum (smooth x half)

def compatible (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) : Prop :=
  LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin →
  LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin

theorem support_domain (ne : X 0 ≠ X 1) :
    pack hy ∈ experiment.domain (smooth (pack hx) half) ↔
      LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin ∧ compatible X Y :=
  (domain_pair (mixed_state (hx 0) (hx 1) half.property) hy).trans
    (mixed_pair_tests hx hy ne half)

theorem smoothed_domain (ne : X 0 ≠ X 1) (e d : D) :
    smooth (pack hy) d ∈ experiment.domain (smooth (pack hx) e) ↔ compatible X Y :=
  (domain_pair (mixed_state (hx 0) (hx 1) e.property)
    (mixed_state (hy 0) (hy 1) d.property)).trans (mixed_pair_both hx hy ne e d)

def limitRead (f : M → ℝ≥0∞) (x : M) := ⨆ d : D, f (smooth x d)

theorem weak_physical :
    weakValue X (Y 0) (Y 1) = ⨅ d : D, span R (pack hx) (smooth (pack hy) d) :=
  iInf_congr (fun d => physical hx (mixed_state (hy 0) (hy 1) d.property))

theorem joint_value :
    weakValue X (Y 0) (Y 1) =
      ⨅ d : D, ⨆ e : D, span R (smooth (pack hx) e) (smooth (pack hy) d) := by
  rw [weak_value_nested hx (hy 0) (hy 1)]
  exact iInf_congr fun d => iSup_congr fun e => physical (mixed_state (hx 0) (hx 1) e.property)
    (mixed_state (hy 0) (hy 1) d.property)

end NestTensor
#print axioms NestTensor.experiment
#print axioms NestTensor.physical
#print axioms NestTensor.exact_spectrum
#print axioms NestTensor.domain_pair
#print axioms NestTensor.half
#print axioms NestTensor.Family
#print axioms NestTensor.compatible
#print axioms NestTensor.support_domain
#print axioms NestTensor.smoothed_domain
#print axioms NestTensor.limitRead
#print axioms NestTensor.weak_physical
#print axioms NestTensor.joint_value
