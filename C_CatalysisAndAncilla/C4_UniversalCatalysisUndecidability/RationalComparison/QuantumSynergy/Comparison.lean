import QuantumSynergy.Dichotomy
import QuantumSynergy.Products
import QuantumSynergy.SubsetTransfer

namespace QuantumSynergy
open MultiHypCatalysis
open scoped ENNReal

variable {d s : ℕ}

abbrev WordPair := FreeGroup Bool × FreeGroup Bool

/-- The reference is the trivial one-dimensional six-row experiment.
J is fixed throughout each rate calculation; its dimension is unrestricted. -/
def Future (rel : ℝ≥0∞ → ℝ≥0∞ → Prop) (L : Experiment 6 d) : Prop :=
  ∀ {j : ℕ} (J : Experiment 6 j), 0 < j → IsValidExperiment J →
  ∀ {a b : ℕ}, 0 < b → ∀ (X : Experiment 6 a), IsValidExperiment X →
    (∀ i k, LinearMap.range (X i).mulVecLin = LinearMap.range (X k).mulVecLin) →
    Function.Injective X → ∀ (Y : Experiment 6 b), IsValidExperiment Y →
      rel (CatalystCenterPetz.catalyticAsymptoticRate X Y (expTensor (trivialOneDimExp 6) J))
        (CatalystCenterPetz.catalyticAsymptoticRate X Y (expTensor L J))

def FutureTest (rel : ℝ≥0∞ → ℝ≥0∞ → Prop) (L : Experiment 6 d) (q : ℕ) : Prop :=
  ∀ {j : ℕ} (J : Experiment 6 j), IsPairwiseNonOrthogonal J →
    rel (CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
      (expTensor (trivialOneDimExp 6) J))
      (CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
        (expTensor L J))

theorem on_test (rel : ℝ≥0∞ → ℝ≥0∞ → Prop) {L : Experiment 6 d}
    (all : Future rel L) (q : ℕ) : FutureTest rel L q := by
  intro j J hj
  obtain ⟨hx,inj,hy⟩ := task_states q (by decide : 3 ≤ 6)
  exact all J hj.1 hj.2.1 (by decide) _ hx.isValid (faithful_ranges hx) inj _ hy.isValid

theorem future_of_subsets (L : Experiment 6 d) (hl : IsPairwiseNonOrthogonal L)
    (same : UniversalAuxActiveSubsetEquiv L) : Future Eq L := by
  intro j J hj valid a b hb X hx he inj Y hy
  exact (subset_transfer hb X hx he inj Y hy (expTensor L J)
    (expTensor (trivialOneDimExp 6) J) (Nat.mul_pos hl.1 hj) (Nat.mul_pos Nat.one_pos hj)
    (joint_valid _ _ hl.2.1 valid) (joint_valid _ _ trivial_nonorth.2.1 valid)
    (same j J)).symm

theorem alone_inert (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair) :
    CommonEquality (catalystOfF2ProdWord hs g w) ∧ CommonEquality (trivialOneDimExp 6) := by
  obtain ⟨hl,sp,_,walk⟩ := (six_hyp_universal_catalysis_undecidability_reduction hs g).1 w
  refine ⟨(semantic_iff (by decide) _ hl).mpr walk,
    (semantic_iff (by decide) _ trivial_nonorth).mpr ⟨_,sp,?_⟩⟩
  rw [matWordProd_trivialOneDimExp]
  exact one_ne_zero

/-- One finite partner separates all the numerical tests at once. -/
def Separates (L : Experiment 6 d) : Prop :=
  ∃ (j : ℕ) (J : Experiment 6 j), IsPairwiseNonOrthogonal J ∧ CommonEquality J ∧
    Simultaneous (expTensor L J) ∧ ∀ q : ℕ,
      CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
        (expTensor (trivialOneDimExp 6) J) ≤ ENNReal.ofReal (1 / ((q : ℝ) + 3)) ∧
      1 ≤ CatalystCenterPetz.catalyticAsymptoticRate (sourceAt q 6) (targetAt q 6)
        (expTensor L J)

theorem separation_of_mem (hs : 1 ≤ s) (g : Fin s → WordPair) (w : WordPair)
    (mem : w ∈ f2ProdSubgroup g) : Separates (catalystOfF2ProdWord hs g w) := by
  have red := six_hyp_universal_catalysis_undecidability_reduction hs g
  obtain ⟨j,J,hj,wj,wk,miss⟩ := red.2.2.1 w mem
  have base : CommonEquality (expTensor (trivialOneDimExp 6) J) := (semantic_iff (by decide) _ (joint_nonorth _ _ trivial_nonorth hj)).mpr wk
  have prod := joint_nonorth _ _ (red.1 w).1 hj
  have bad : ¬ CommonEquality (expTensor (catalystOfF2ProdWord hs g w) J) := fun good => miss ((semantic_iff (by decide) _ prod).mp good)
  refine ⟨j,J,hj,(semantic_iff (by decide) _ hj).mpr wj,
    (simultaneous_iff (by decide) _ prod).mpr bad,fun q => ?_⟩
  obtain ⟨hx,inj,hy⟩ := task_states q (by decide : 3 ≤ 6)
  rw [base (by decide) _ hx.isValid (faithful_ranges hx) inj _ hy.isValid]
  obtain ⟨a,b⟩ := scalable_test q (by decide) _ prod
  exact ⟨scalable_cap q (by decide),b.mp (a.mp bad)⟩

end QuantumSynergy
