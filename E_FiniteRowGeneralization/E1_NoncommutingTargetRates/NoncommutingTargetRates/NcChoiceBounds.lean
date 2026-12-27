import NcChoice

namespace NoncommutingTargetRates
open Real Finset

variable {T D : Type} [Fintype T] [Preorder T] [Fintype D] [Nonempty D] {a ε : ℝ} {h : ℕ}

variable {γ : T → ℝ} {u : T} {s M : ℝ}

omit [Fintype T] [Nonempty D] in
theorem ChoiceData.decay (c : ChoiceData T D h a ε γ u s) (i : T) (m : ℕ) :
    ((1-γ i)⁻¹)^m ≤ exp (a*m/8) := by
  have ht : 0 < 1 - γ i := by linarith only [c.half i]
  rw [← log_le_log_iff (pow_pos (inv_pos.mpr ht) m) (exp_pos _),log_exp,log_pow,log_inv]
  linarith only [mul_le_mul_of_nonneg_left (c.adj i).le (Nat.cast_nonneg (α:=ℝ) m)]

omit [Fintype T] [Nonempty D] in
theorem ChoiceData.terminal (c : ChoiceData T D h a ε γ u s) {i j : T} (hij : i < j)
    (m : ℕ) (hM : 1 ≤ M)
    (hM' : M ≤ DimCd (Fintype.card D) ^ (4*h+5) * FloorRate D (γ j)) :
    (1 + DimCd (Fintype.card D) * M * γ i)^m ≤ exp (m*ChoiceGap h a) := by
  have hc := zero_le_one.trans (dim_cd_one (Fintype.card D))
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' hc) (c.pos i).le
  rw [← mul_assoc,← pow_succ'] at hv
  have hp : 0 < 1 + DimCd (Fintype.card D) * M * γ i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hc
      (zero_le_one.trans hM)) (c.pos i).le)
  rw [← log_le_log_iff (pow_pos hp m) (exp_pos _),log_exp,log_pow]
  exact mul_le_mul_of_nonneg_left ((log_le_log hp (add_le_add_right hv 1)).trans
    (c.lower i j hij).le) (Nat.cast_nonneg _)

omit [Fintype T] in
theorem ChoiceData.series_at (c : ChoiceData T D h a ε γ u s)
    {m l g : ℕ} {δ ρ : ℝ} (hd : 0 ≤ δ) (hq : δ ≤ ρ) (hr : ρ ≤ s)
    (hl : (l:ℝ) ≤ m*δ) (hg : (g:ℝ) ≤ m*ρ) (hM : 1 ≤ M) (hM' : M ≤ ChoiceMax D h γ u) :
    (DimSeries m l (Fintype.card D))^4 * (DimSeries m g (DimRate (Fintype.card D) M))^2 ≤
      exp (m*ChoiceGap h a) := by
  have hw := zero_le_one.trans (dim_scale_one _ (Fintype.card_pos (α:=D)) hM)
  have hh : DimRate (Fintype.card D) M ≤ DimRate (Fintype.card D) (ChoiceMax D h γ u) :=
    mul_le_mul_of_nonneg_left hM' (by dsimp only; positivity)
  refine le_trans ?_ (c.series hd hq hr hl hg)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dim_series_nonneg _ _ hw)
    (dim_series_mono _ _ hw hh) 2) (by positivity)

theorem choice_path_exp (h : ℕ) (ha : 0 < a) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop,
      B * exp (m * ((2*(h:ℝ)+3)*ChoiceGap h a)) ≤ exp (a*m/4) := by
  have hp := sub_pos.mpr (choice_path h ha)
  filter_upwards [Filter.eventually_ge_atTop
    ⌈log B / (a/4-(2*(h:ℝ)+3)*ChoiceGap h a)⌉₊] with m hm
  have ht := (div_le_iff₀ hp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  rw [← log_le_log_iff (mul_pos hb (exp_pos _)) (exp_pos _),
    log_mul hb.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [ht]

end NoncommutingTargetRates
