import Mathlib

namespace SymmetricCondition
open Finset MvPolynomial
variable {σ : Type} [Fintype σ]

theorem finite_divisors (S : Set (σ →₀ ℕ)) :
    ∃ D : Finset (σ →₀ ℕ), (∀ d ∈ D, d ∈ S) ∧ ∀ a ∈ S, ∃ d ∈ D, d ≤ a := by
  classical
  let T := {x | Minimal (· ∈ S) x}
  have ha : IsAntichain (· ≤ ·) T := by
    intro x hx y hy hxy h
    exact hxy (le_antisymm h (hy.2 hx.1 h))
  have hT := ha.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE T)
  refine ⟨hT.toFinset, fun d hd => (hT.mem_toFinset.mp hd).1, fun a ha' => ?_⟩
  obtain ⟨d, hd, h⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal ha'
  exact ⟨d, hT.mem_toFinset.mpr h, hd⟩

theorem degree_ceiling (w : σ → ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : σ →₀ ℕ, Finsupp.weight w a ≤ m * a.degree := by
  obtain ⟨m, hm⟩ := (Set.finite_range w).bddAbove
  refine ⟨m+1, by omega, fun a => ?_⟩
  rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hm (Set.mem_range_self i)))

variable [LinearOrder σ]

theorem lex_weights (F : Finset (σ →₀ ℕ)) :
    ∃ w : σ → ℕ, (∀ i, 0 < w i) ∧
      ∀ a ∈ F, ∀ b : σ →₀ ℕ, toLex a < toLex b → Finsupp.weight w a < Finsupp.weight w b := by
  classical
  let B := F.sup Finsupp.degree + 2
  have hb : 1 < B := by unfold B; omega
  let r (i : σ) := (univ.filter fun j => i < j).card
  have hr : StrictAnti r := by
    intro i j hij
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, hij.trans (mem_filter.mp hx).2⟩, ?_⟩
    intro h
    exact lt_irrefl j (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hij⟩))).2
  let w (i : σ) := B ^ r i
  refine ⟨w, fun i => pow_pos (by omega) _, ?_⟩
  intro a ha b hab
  obtain ⟨i, hi, hlt⟩ : ∃ i, (∀ j, j < i → a j = b j) ∧ a i < b i := hab
  have hB : a.degree < B := by
    have := le_sup (f := Finsupp.degree) ha
    unfold B
    omega
  have htail : (∑ j ∈ univ.filter (i < ·), a j * w j) < w i := by
    by_cases hz : r i = 0
    · have he : univ.filter (i < ·) = ∅ := card_eq_zero.mp hz
      simp [he,w,hz]
    calc
      _ ≤ ∑ j ∈ univ.filter (i < ·), a j * B ^ (r i - 1) := by
        refine sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
        have := hr (mem_filter.mp hj).2
        omega
      _ ≤ a.degree * B ^ (r i - 1) := by
        rw [← sum_mul, Finsupp.degree_eq_sum]
        exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
      _ < B * B ^ (r i - 1) := Nat.mul_lt_mul_of_pos_right hB (pow_pos (by omega) _)
      _ = w i := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  simp only [smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not univ (i < ·), ← sum_filter_add_sum_filter_not univ (i < ·) (fun j => b j * w j)]
  have hmem : i ∈ univ.filter (fun j => ¬ i < j) := by simp
  rw [← sum_erase_add _ (fun j => a j * w j) hmem, ← sum_erase_add _ (fun j => b j * w j) hmem]
  have he : ∑ j ∈ (univ.filter (fun j => ¬ i < j)).erase i, a j * w j =
      ∑ j ∈ (univ.filter (fun j => ¬ i < j)).erase i, b j * w j := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rw [hi j (lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hj').2) hne)]
  rw [he]
  have hb' := Nat.mul_le_mul_right (w i) (show a i + 1 ≤ b i from hlt)
  rw [add_mul,one_mul] at hb'
  omega

end SymmetricCondition
