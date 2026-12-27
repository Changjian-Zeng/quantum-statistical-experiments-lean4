import NcChoiceBase

namespace NoncommutingTargetRates
open Real Finset

variable {T D : Type} [Fintype T] [Preorder T] [Fintype D] [Nonempty D] {a ε : ℝ} {h : ℕ}

structure ChoiceSpec (T D : Type) [Preorder T] [Fintype D] (h : ℕ) (a ε : ℝ)
    (γ : T → ℝ) : Prop where
  pos : ∀ i, 0 < γ i
  half : ∀ i, γ i < 1/2
  small : ∀ i, γ i < ε
  adj : ∀ i, -log (1-γ i) < a/8
  equal : ∀ i j, i ≤ j → j ≤ i → γ i = γ j
  rate : ∀ i, 1 ≤ FloorRate D (γ i)
  lower : ∀ i j, i < j →
    log (1 + DimCd (Fintype.card D) ^ (4*h+6) * FloorRate D (γ j) * γ i) < ChoiceGap h a

theorem choice_rate (D : Type) [Fintype D] [Nonempty D] {x : ℝ} (hx : 0 < x)
    (hu : x ≤ 1/2) : 1 ≤ FloorRate D x := by
  have hd : (1:ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hp : 0 < FloorMu D x := by dsimp only; positivity
  have hs : 1 ≤ 2 * (Fintype.card D:ℝ) * (Fintype.card D + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht : FloorMu D x ≤ 1 := (div_le_self hx.le hs).trans (by linarith)
  exact (one_le_div hp).mpr (ht.trans (dim_cd_one _))

theorem choice_rate_cancel (D : Type) [Fintype D] (h : ℕ) {x : ℝ} (hx : 0 < x) :
    DimCd (Fintype.card D) ^ (4*h+6) * FloorRate D x * x =
      ChoiceMass (Fintype.card D) h := by
  dsimp only
  rw [div_div_eq_mul_div,mul_assoc,div_mul_cancel₀ _ hx.ne']

theorem choice_lower_bound (D : Type) [Fintype D] [Nonempty D] (h : ℕ)
    (ha : 0 < a) {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) (hy : 0 < y)
    (hxy : y ≤ x * ChoiceRatio (Fintype.card D) h a) :
    log (1 + DimCd (Fintype.card D) ^ (4*h+6) * FloorRate D x * y) < ChoiceGap h a := by
  have hc := zero_le_one.trans (choice_rate D hx hu)
  have hd := zero_le_one.trans (dim_cd_one (Fintype.card D))
  have hs := mul_nonneg (pow_nonneg hd (4*h+6)) hc
  refine (log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hs hy.le))).trans_lt ?_
  rw [add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left hxy hs).trans_lt ?_
  rw [← mul_assoc,choice_rate_cancel D h hx]
  exact (choice_ratio _ h Fintype.card_pos ha).2.2

theorem choice_gamma (T D : Type) [Fintype T] [Preorder T] [Fintype D] [Nonempty D]
    (h : ℕ) (ha : 0 < a) (he : 0 < ε) :
    ChoiceSpec T D h a ε (ChoiceGamma (Fintype.card D) h a ε) := by
  let d := Fintype.card D
  let γ : T → ℝ := ChoiceGamma d h a ε
  obtain ⟨hs,hs',hs'',hsε⟩ := choice_seed ha he
  obtain ⟨hq,hq',_⟩ := choice_ratio d h Fintype.card_pos ha
  have hp (i : T) : 0 < γ i := mul_pos hs (pow_pos hq _)
  have hx (i : T) : γ i ≤ ChoiceSeed a ε :=
    mul_le_of_le_one_right hs.le (pow_le_one₀ hq.le hq')
  have hu (i : T) : γ i < 1/2 := ((hx i).trans hs').trans_lt (by norm_num)
  refine ⟨hp,hu,fun i => (hx i).trans_lt hsε,fun i =>
    choice_log (hp i) ((hx i).trans hs') ((hx i).trans hs''),?_,
    fun i => choice_rate D (hp i) (hu i).le,?_⟩
  · intro i j hij hji
    exact congrArg (fun n => ChoiceSeed a ε * ChoiceRatio d h a ^ n) (upper_count_eq hij hji)
  · intro i j hij
    apply choice_lower_bound D h ha (hp j) (hu j).le (hp i)
    have hv := pow_le_pow_of_le_one hq.le hq' (Nat.succ_le_of_lt (upper_count_lt hij))
    rw [pow_succ] at hv
    exact (mul_le_mul_of_nonneg_left hv hs.le).trans (mul_assoc _ _ _).symm.le

end NoncommutingTargetRates
