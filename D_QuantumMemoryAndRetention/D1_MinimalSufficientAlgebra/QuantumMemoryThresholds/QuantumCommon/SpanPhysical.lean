import QuantumCommon.Sufficient
import QuantumCommon.SpanSmall

/-! Finite witnesses for failure of exact preparation. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem prepared_small_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ max 2 (2 * Fintype.card ο - 2) →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  classical
  rw [prepared_iff_tests hx hy,small_support_iff]
  constructor
  · intro h U hu
    exact prepare_of_tests (fun i => hx i) (fun i => hy i) (h U (Set.toFinite _) hu)
  · intro h U _ hu
    exact (prepared_iff_tests (fun i : ↥U => hx i) (fun i : ↥U => hy i)).mp (h U hu)

theorem prepared_bit_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ho : Fintype.card ο ≤ 2) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ 2 →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  rw [prepared_small_iff hx hy,show max 2 (2 * Fintype.card ο - 2) = 2 by omega]

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

theorem subset_positive_prepared_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (T : Finset (Fin h)) :
    0 < subsetAsymptoticRate T P Q ↔
      Prepared (fun i : ↥T => P i) (fun i : ↥T => Q i) := by
  rw [active_positive_one hp hq]
  simp only [activeBlocks,plain_one_iff,Prepared]

theorem positive_local_of_prepared (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (k : ℕ)
    (hs : Prepared P Q ↔ ∀ U : Set (Fin h), U.ncard ≤ k →
      Prepared (fun i : ↥U => P i) (fun i : ↥U => Q i)) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q := by
  classical
  rw [ordinary_positive_iff hp hq]
  change Prepared P Q ↔ _
  rw [hs]
  constructor
  · intro h T ht
    apply (subset_positive_prepared_iff hp hq T).mpr
    exact h (↑T) (by simpa using ht)
  · intro H S hs
    have ht := (subset_positive_prepared_iff hp hq S.toFinset).mp
      (H _ (by rw [← Set.ncard_coe_finset, Set.coe_toFinset];exact hs))
    obtain ⟨n,hn,Φ,hΦ⟩ := ht
    exact ⟨n,hn,Φ,fun i => hΦ ⟨i.val, Set.mem_toFinset.mpr i.property⟩⟩

theorem ordinary_positive_small_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ max 2 (2*b - 2) → 0 < subsetAsymptoticRate T P Q := by
  apply positive_local_of_prepared hp hq
  simpa only [Fintype.card_fin] using
    prepared_small_iff ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq)

theorem ordinary_zero_small_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    unassistedAsymptoticRate P Q = 0 ↔
      ∃ T : Finset (Fin h), T.card ≤ max 2 (2*b - 2) ∧ subsetAsymptoticRate T P Q = 0 := by
  simpa only [not_forall, not_imp, exists_prop, nonpos_iff_eq_zero, not_lt]
    using not_congr (ordinary_positive_small_iff hp hq)

end QuantumCommon

