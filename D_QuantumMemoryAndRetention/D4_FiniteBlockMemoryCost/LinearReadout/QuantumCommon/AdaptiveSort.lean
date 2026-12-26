import QuantumCommon.Core
import Mathlib.Data.Fin.Tuple.Sort

/-! Ordering nonnegative pairs once for every strict ratio cut. -/
namespace QuantumCommon

private theorem ratio_strict {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    z * b < a ↔ z / (1 + z) < a / (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have hu : a = 0 := by linarith
    have hv : b = 0 := by linarith
    have hn : 0 ≤ z / (1 + z) := by positivity
    simp [hu, hv, not_lt_of_ge hn]
  rw [div_lt_div_iff₀ (by positivity) h]
  constructor <;> intro hi <;> nlinarith only [hi]

private theorem initial_count {d : ℕ} (S : Finset (Fin d))
    (hd : ∀ i j, i ≤ j → j ∈ S → i ∈ S) (l : Fin d) :
    l ∈ S ↔ l.val < S.card := by
  constructor
  · intro hl
    have hi : Finset.Iic l ⊆ S := fun i h => hd i l (Finset.mem_Iic.mp h) hl
    have he := Finset.card_le_card hi
    rw [Fin.card_Iic] at he
    exact he
  · intro h
    by_contra hn
    have hi : S ⊆ Finset.Iio l := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hle => hn (hd l j hle hj))
    have he := Finset.card_le_card hi
    rw [Fin.card_Iio] at he
    exact (not_le.mpr h) he

theorem adaptive_sort {I : Type} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∃ (e : Fin (Fintype.card I) ≃ I) (k : ℝ → ℕ), Antitone k ∧
      (∀ z, k z ≤ Fintype.card I) ∧
      ∀ z, 0 ≤ z → ∀ l, z * b (e l) < a (e l) ↔ l.val < k z := by
  let f := (Fintype.equivFin I).symm
  let g := fun i => -(a (f i) / (a (f i) + b (f i)))
  let e := (Tuple.sort g).trans f
  let S := fun z : ℝ => Finset.univ.filter (fun i => z * b (e i) < a (e i))
  have hs (z i) : i ∈ S z ↔ z * b (e i) < a (e i) := by simp [S]
  refine ⟨e, fun z => (S z).card, ?_, ?_, ?_⟩
  · intro z w hzw
    refine Finset.card_le_card fun i hi => (hs z i).mpr ?_
    exact (mul_le_mul_of_nonneg_right hzw (hb _)).trans_lt ((hs w i).mp hi)
  · intro z
    simpa only [Fintype.card_fin] using Finset.card_le_univ (S z)
  · intro z hz l
    refine (hs z l).symm.trans (initial_count (S z) ?_ l)
    intro i j hij hj
    have h : -(a (e i) / (a (e i) + b (e i))) ≤ -(a (e j) / (a (e j) + b (e j))) :=
      Tuple.monotone_sort g hij
    exact (hs z i).mpr ((ratio_strict (ha _) (hb _) hz).mpr
      (((ratio_strict (ha _) (hb _) hz).mp ((hs z j).mp hj)).trans_le (neg_le_neg_iff.mp h)))

end QuantumCommon
