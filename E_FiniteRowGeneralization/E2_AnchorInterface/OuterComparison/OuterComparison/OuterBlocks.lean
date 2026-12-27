import OuterComparison.OuterNested
import OuterComparison.OuterPower
import OuterComparison.OrderCutPower
import OuterComparison.OuterPowerRate
import QuantumCommon.Operational

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def outerWords (X : τ → Sq I) (n : ℕ) (i : τ) := tensorPowerMat (X i) n

def outerInside (P : Sq I) (X : τ → Sq I) (i : τ) : ℝ :=
  1 - outerMass P X i

def outerBlocks (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (n m : ℕ) : Prop :=
  OuterNested (outerWords X n) o (outerWords Y m)

def outerFixed [Fintype τ] [DecidableEq τ] (X : τ → Sq I) (Y : τ → Sq J)
    (o : τ) (n m : ℕ) : Prop :=
  Exact (fun i => outerWords X n i ⊗ₖ outerRegister id o i)
    (fun i => outerWords Y m i ⊗ₖ outerRegister id o i)

theorem outer_words_rows (h : OuterRows X Y o P Q) (n m : ℕ) :
    OuterRows (outerWords X n) (outerWords Y m) o (outerPower P n) (outerPower Q m) :=
  ⟨fun i => tensorPowerMat_isQuantumState (h.input i) n,
   fun i => tensorPowerMat_isQuantumState (h.target i) m,
   outer_power_projection (h.input o) h.sourceProjection n,
   outer_power_projection (h.target o) h.targetProjection m,
   fun i => outer_power_interior (h.target o) (h.target i) h.targetProjection (h.interior i) m⟩

theorem outer_fixed_blocks [Fintype τ] [DecidableEq τ] (h : OuterRows X Y o P Q) :
    outerBlocks X Y o = outerFixed X Y o :=
  funext fun n => funext fun m => propext (outer_label_iff (outer_words_rows h n m))

theorem outer_inside_range (hx : ∀ i, IsQuantumState (X i)) (hp : OuterProjection (X o) P)
    (i : τ) : outerInside P X i ∈ Set.Icc (0:ℝ) 1 := by
  have b := (outer_mass_bounds (hx i) hp.1 hp.2.1).2
  exact ⟨sub_nonneg.mpr b.2,sub_le_self _ b.1⟩

theorem outer_mass_words (hx : ∀ i, IsQuantumState (X i)) (hp : OuterProjection (X o) P)
    (n : ℕ) (i : τ) :
    outerMass (outerPower P n) (outerWords X n) i = 1 - outerInside P X i ^ n :=
  outer_power_mass (hx o) hp (hx i) n

theorem outer_blocks_test [Fintype τ] (h : OuterRows X Y o P Q) (n m : ℕ) :
    outerBlocks X Y o n m ↔ ∀ i, outerInside P X i ^ n ≤ outerInside Q Y i ^ m := by
  refine (outer_nested_test (outer_words_rows h n m)).trans (forall_congr' fun i => ?_)
  rw [outer_mass_words h.input h.sourceProjection,outer_mass_words h.target h.targetProjection,
    sub_le_sub_iff_left]

theorem outer_blocks_gap [Fintype τ] (h : OuterRows X Y o P Q) (n m : ℕ) (r : ℝ) :
    OuterNear (outerWords Y m) (outer_words_rows h n m).target o
      (OuterNested (outerWords X n) o) r ↔
    ∀ i, max (outerInside P X i ^ n - outerInside Q Y i ^ m) 0 < r := by
  refine (outer_gap_test (outer_words_rows h n m) r).2.trans (forall_congr' fun i => ?_)
  rw [outerGap,outer_mass_words h.input h.sourceProjection,
    outer_mass_words h.target h.targetProjection,sub_sub_sub_cancel_left]

def OuterSlopes (u v : τ → ℝ) (t : ℝ) : Prop :=
  ∀ i, t = 0 ∨ u i = 0 ∨ v i = 1 ∨
    (0 < u i ∧ 0 < v i ∧ v i < 1 ∧ t ≤ Real.log (u i) / Real.log (v i))

/-- All positive block lengths and the eventual floor criterion agree,
including the real boundary. The auxiliary must be supported at the anchor. -/
theorem outer_rates [Fintype τ] (h : OuterRows X Y o P Q) {t : ℝ} (ht : 0 ≤ t) :
    (EventuallyFloor (outerBlocks X Y o) t ↔ OuterSlopes (outerInside P X) (outerInside Q Y) t) ∧
    ((∀ n : ℕ, 0 < n → outerBlocks X Y o n ⌊t * n⌋₊) ↔
      OuterSlopes (outerInside P X) (outerInside Q Y) t) := by
  have x := outer_inside_range h.input h.sourceProjection
  have y := outer_inside_range h.target h.targetProjection
  unfold EventuallyFloor
  simp only [outer_blocks_test h]
  exact ⟨outer_power_eventual (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (y i).1) (fun i => (y i).2) ht,
    outer_power_rate (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (y i).1) (fun i => (y i).2) ht⟩

theorem outer_rates_fixed [Fintype τ] [DecidableEq τ] (h : OuterRows X Y o P Q)
    {t : ℝ} (ht : 0 ≤ t) :
    EventuallyFloor (outerBlocks X Y o) t ↔
      ∀ n : ℕ, 0 < n → outerFixed X Y o n ⌊t * n⌋₊ := by
  rw [← outer_fixed_blocks h]
  exact (outer_rates h ht).1.trans (outer_rates h ht).2.symm

end QuantumCommon
