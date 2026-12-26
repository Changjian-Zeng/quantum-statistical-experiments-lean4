import QuantumSynergy.Comparison
import QuantumSynergy.ShortWalk

namespace QuantumSynergy
open MultiHypCatalysis

/-- Compare all valid partners of dimension at most k on the common-support task domain. -/
def Limited {d : ℕ} (L : Experiment 6 d) (k : ℕ) : Prop :=
  ∀ {j : ℕ} (J : Experiment 6 j), j ≤ k → 0 < j → IsValidExperiment J →
  ∀ {a b : ℕ}, 0 < b → ∀ (X : Experiment 6 a), IsValidExperiment X →
    (∀ i r, LinearMap.range (X i).mulVecLin = LinearMap.range (X r).mulVecLin) →
    Function.Injective X → ∀ (Y : Experiment 6 b), IsValidExperiment Y →
      CatalystCenterPetz.catalyticAsymptoticRate X Y (expTensor (trivialOneDimExp 6) J) =
        CatalystCenterPetz.catalyticAsymptoticRate X Y (expTensor L J)

theorem future_limited {d : ℕ} (L : Experiment 6 d) (all : Future Eq L) (k : ℕ) : Limited L k := by
  intro j J _ hj valid a b hb X hx he inj Y hy
  exact all J hj valid hb X hx he inj Y hy

theorem all_limited {d : ℕ} (L : Experiment 6 d) (a : ∀ k, Limited L k) : Future Eq L := by
  intro j J hj valid m n hn X hx he inj Y hy
  exact a j J le_rfl hj valid hn X hx he inj Y hy

private theorem partner_subsets {d k j : ℕ} (L : Experiment 6 d) (J : Experiment 6 j)
    (bound : j ≤ k) (nozero : ∀ w : List (Fin 6), w.length ≤ 6*k → matWordProd L w ≠ 0)
    (S : Finset (Fin 6)) :
    HasSubsetSpanningWord (expTensor (trivialOneDimExp 6) J) S ↔
      HasSubsetSpanningWord (expTensor L J) S := by
  have base (w : List (Fin 6)) :
      matWordProd (expTensor (trivialOneDimExp 6) J) w ≠ 0 ↔ matWordProd J w ≠ 0 := by
    rw [matWordProd_expTensor, matTensor_ne_zero_iff, matWordProd_trivialOneDimExp,
      and_iff_right (one_matrix_ne_zero Nat.one_pos)]
  constructor
  · rintro ⟨w, sub, hit, live⟩
    obtain ⟨v, sub', hit', live', len⟩ := short_subset J S ⟨w, sub, hit, (base w).mp live⟩
    refine ⟨v, sub', hit', ?_⟩
    rw [matWordProd_expTensor, matTensor_ne_zero_iff]
    exact ⟨nozero v (len.trans (Nat.mul_le_mul_left 6 bound)), live'⟩
  · rintro ⟨w, sub, hit, live⟩
    rw [matWordProd_expTensor, matTensor_ne_zero_iff] at live
    exact ⟨w, sub, hit, (base w).mpr live.2⟩

theorem bounded_future {d k : ℕ} (L : Experiment 6 d) (hl : IsPairwiseNonOrthogonal L)
    (nozero : ∀ w : List (Fin 6), w.length ≤ 6*k → matWordProd L w ≠ 0) : Limited L k := by
  intro j J bound hj valid a b hb X hx he inj Y hy
  exact subset_transfer hb X hx he inj Y hy (expTensor (trivialOneDimExp 6) J) (expTensor L J)
    (Nat.mul_pos Nat.one_pos hj) (Nat.mul_pos hl.1 hj) (joint_valid _ _ trivial_nonorth.2.1 valid)
    (joint_valid _ _ hl.2.1 valid) (partner_subsets L J bound nozero)

end QuantumSynergy
