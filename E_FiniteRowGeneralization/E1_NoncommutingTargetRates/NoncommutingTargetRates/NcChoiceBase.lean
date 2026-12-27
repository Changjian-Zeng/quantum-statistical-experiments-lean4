import NcFloorLetter
import NcCostWeight

namespace NoncommutingTargetRates
open Real Finset

variable {T D : Type} [Fintype T] [Preorder T] [Fintype D] [Nonempty D] {a ε : ℝ} {h : ℕ}

scoped notation "UpperCount" => (fun {T : Type} [Preorder T] (i : T) =>
  Nat.card (Subtype (fun j => i < j)))

scoped notation "ChoiceGap" => (fun (h : ℕ) (a : ℝ) => a / (32*((h:ℝ)+1)))

scoped notation "ChoiceMass" => (fun (d h : ℕ) =>
  DimCd d ^ (4*h+6) * (DimCd d * (2*(d:ℝ)*(d+1))))

scoped notation "ChoiceRatio" => (fun (d h : ℕ) (a : ℝ) =>
  min (1/2) (ChoiceGap h a / (2 * ChoiceMass d h)))

scoped notation "ChoiceSeed" => (fun (a ε : ℝ) => min (1/4) (min (a/32) (ε/2)))

scoped notation "ChoiceGamma" => (fun {T : Type} [Preorder T] (d h : ℕ) (a ε : ℝ) (i : T) =>
  ChoiceSeed a ε * ChoiceRatio d h a ^ UpperCount i)

theorem upper_count_lt {i j : T} (hij : i < j) : UpperCount j < UpperCount i := by
  classical
  dsimp only
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Fintype.card_subtype]
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,lt_trans hij (mem_filter.mp hk).2⟩,?_⟩
  intro h
  exact lt_irrefl j (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hij⟩))).2

omit [Fintype T] in
theorem upper_count_eq {i j : T} (hij : i ≤ j) (hji : j ≤ i) :
    UpperCount i = UpperCount j := by
  have he : (fun k => i < k) = (fun k => j < k) := by
    funext k
    exact propext ⟨lt_of_le_of_lt hji,lt_of_le_of_lt hij⟩
  dsimp only
  rw [he]

theorem choice_gap_pos (h : ℕ) (ha : 0 < a) : 0 < ChoiceGap h a := by
  dsimp only
  positivity

theorem choice_ratio (d h : ℕ) (hd : 0 < d) (ha : 0 < a) :
    0 < ChoiceRatio d h a ∧ ChoiceRatio d h a ≤ 1 ∧
      ChoiceMass d h * ChoiceRatio d h a < ChoiceGap h a := by
  have hc : 0 < ChoiceMass d h := by dsimp only; positivity
  have hg := choice_gap_pos h ha
  have hq := min_le_right (1/2:ℝ) (ChoiceGap h a / (2 * ChoiceMass d h))
  have hu := (le_div_iff₀ (mul_pos (by norm_num) hc)).mp hq
  refine ⟨lt_min (by norm_num) (div_pos hg (mul_pos (by norm_num) hc)),
    (min_le_left _ _).trans (by norm_num),?_⟩
  linarith only [hu,hg]

theorem choice_seed (ha : 0 < a) (he : 0 < ε) :
    0 < ChoiceSeed a ε ∧ ChoiceSeed a ε ≤ 1/4 ∧
      ChoiceSeed a ε ≤ a/32 ∧ ChoiceSeed a ε < ε :=
  ⟨by dsimp only; positivity,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self he)⟩

theorem choice_log {x : ℝ} (hx : 0 < x) (h : x ≤ 1/4) (hu : x ≤ a/32) :
    -log (1-x) < a/8 := by
  have hh : 0 < 1-x := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hh)).trans_lt ?_
  have ht : (1-x)⁻¹ ≤ 1+2*x := by
    rw [inv_le_iff_one_le_mul₀ hh]
    nlinarith
  linarith

end NoncommutingTargetRates
