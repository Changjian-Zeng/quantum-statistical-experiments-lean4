import QuantumFlags.CountCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! A shared uniform integer realizes the ordered coupling. Counting below
each threshold recovers the exact marginal numerators without rounding. -/

namespace QuantumFlags

theorem binomialMass_mono (n a b shift : ℕ) : Monotone (binomialMass n a b shift) := by
  intro k l h
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j + shift ≤ k
  · rw [ite_eq_left hj, ite_eq_left (hj.trans h)]
  · rw [ite_eq_right hj]
    exact Nat.zero_le _

theorem sourceCount_mono : Monotone sourceCount :=
  fun _ _ h => Nat.mul_le_mul_left 15 (binomialMass_mono 28 4 11 14 h)

theorem targetCount_mono : Monotone targetCount := binomialMass_mono 29 11 4 0

theorem sourceCount_le (k : ℕ) : sourceCount k ≤ 15^29 :=
  (sourceCount_mono (le_max_left k 42)).trans
    (count_cuts_normalized _ (le_max_right k 42)).1.le

theorem targetCount_le (k : ℕ) : targetCount k ≤ 15^29 :=
  (targetCount_mono (le_max_left k 42)).trans
    (count_cuts_normalized _ (le_max_right k 42)).2.le

/-- The first cut above the integer. The fallback is never used on the
uniform sample space. -/
noncomputable def countQuantile (f : ℕ → ℕ) (u : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, u < f n then Nat.find h else 0

noncomputable def sourceQuantile := countQuantile sourceCount
noncomputable def targetQuantile := countQuantile targetCount

private theorem countQuantile_le_iff (f : ℕ → ℕ) (mono : Monotone f)
    (top : f 42 = 15^29) {u : ℕ} (hu : u < 15^29) (k : ℕ) :
    countQuantile f u ≤ k ↔ u < f k := by
  classical
  have h : ∃ n, u < f n := ⟨42, by rw [top]; exact hu⟩
  rw [countQuantile, dite_eq_left h]
  exact ⟨fun hle => lt_of_lt_of_le (Nat.find_spec h) (mono hle),
    fun hk => Nat.find_min' h hk⟩

theorem sourceQuantile_le_iff {u : ℕ} (hu : u < 15^29) (k : ℕ) :
    sourceQuantile u ≤ k ↔ u < sourceCount k :=
  countQuantile_le_iff _ sourceCount_mono (count_cuts_normalized 42 le_rfl).1 hu k

theorem targetQuantile_le_iff {u : ℕ} (hu : u < 15^29) (k : ℕ) :
    targetQuantile u ≤ k ↔ u < targetCount k :=
  countQuantile_le_iff _ targetCount_mono (count_cuts_normalized 42 le_rfl).2 hu k

theorem ordered_counts {u : ℕ} (hu : u < 15^29) : targetQuantile u ≤ sourceQuantile u :=
  (targetQuantile_le_iff hu _).mpr
    (lt_of_lt_of_le ((sourceQuantile_le_iff hu _).mp le_rfl) (count_cuts _))

private theorem initial_segment_card (P : ℕ → Prop) [DecidablePred P] (b : ℕ)
    (hb : b ≤ 15^29) (h : ∀ u, u < 15^29 → (P u ↔ u < b)) :
    ((Finset.range (15^29)).filter P).card = b := by
  have he : (Finset.range (15^29)).filter P = Finset.range b := by
    ext u
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun ⟨hu, hp⟩ => (h u hu).mp hp, fun hu =>
      ⟨hu.trans_le hb, (h u (hu.trans_le hb)).mpr hu⟩⟩
  rw [he, Finset.card_range]

theorem source_quantile_card (k : ℕ) :
    ((Finset.range (15^29)).filter fun u => sourceQuantile u ≤ k).card = sourceCount k :=
  initial_segment_card _ _ (sourceCount_le k) (fun _ hu => sourceQuantile_le_iff hu k)

theorem target_quantile_card (k : ℕ) :
    ((Finset.range (15^29)).filter fun u => targetQuantile u ≤ k).card = targetCount k :=
  initial_segment_card _ _ (targetCount_le k) (fun _ hu => targetQuantile_le_iff hu k)

theorem joint_quantile_card (k l : ℕ) :
    ((Finset.range (15^29)).filter fun u => sourceQuantile u ≤ k ∧ targetQuantile u ≤ l).card =
      min (sourceCount k) (targetCount l) := by
  apply initial_segment_card _ _ ((min_le_left _ _).trans (sourceCount_le k))
  intro u hu
  rw [sourceQuantile_le_iff hu, targetQuantile_le_iff hu, lt_min_iff]

end QuantumFlags
