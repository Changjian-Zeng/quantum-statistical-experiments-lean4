import NcChoiceEntropy

namespace NoncommutingTargetRates
open Real Finset

variable {T D : Type} [Fintype T] [Preorder T] [Fintype D] [Nonempty D] {a ε : ℝ} {h : ℕ}

scoped notation "ChoiceMax" => (fun {T : Type} (D : Type) [Fintype D]
    (h : ℕ) (γ : T → ℝ) (u : T) =>
  DimCd (Fintype.card D) ^ (4*h+5) * FloorRate D (γ u))

structure ChoiceData (T D : Type) [Preorder T] [Fintype D] (h : ℕ) (a ε : ℝ)
    (γ : T → ℝ) (u : T) (s : ℝ) : Prop extends ChoiceSpec T D h a ε γ where
  maximum : ∀ i, FloorRate D (γ i) ≤ FloorRate D (γ u)
  cap_pos : 0 < s
  cap_half : s < 1/2
  cap_small : s < ε
  entropy : ∀ δ ρ : ℝ, 0 ≤ δ → δ ≤ ρ → ρ ≤ s →
    ChoiceGrowth (Fintype.card D) (ChoiceMax D h γ u) δ ρ < ChoiceGap h a

theorem choice_parameters (T D : Type) [Fintype T] [Nonempty T] [Preorder T]
    [Fintype D] [Nonempty D] (h : ℕ) (ha : 0 < a) (he : 0 < ε) :
    ∃ (γ : T → ℝ) (u : T) (s : ℝ), ChoiceData T D h a ε γ u s := by
  let γ : T → ℝ := ChoiceGamma (Fintype.card D) h a ε
  have hs : ChoiceSpec T D h a ε γ := choice_gamma T D h ha he
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun i => FloorRate D (γ i)) univ_nonempty
  obtain ⟨s,hp,hh,hε,hent⟩ :=
    choice_entropy (Fintype.card D) h (ChoiceMax D h γ u) ha he
  exact ⟨γ,u,s,hs,fun i => hu i (mem_univ _),hp,hh,hε,hent⟩

variable {γ : T → ℝ} {u : T} {s : ℝ}

omit [Fintype T] [Nonempty D] in
theorem ChoiceData.weight (c : ChoiceData T D h a ε γ u s) (i : T) (k : ℕ) (hk : k ≤ 4*h+5) :
    DimCd (Fintype.card D) ^ k * FloorRate D (γ i) ≤ ChoiceMax D h γ u :=
  mul_le_mul (pow_le_pow_right₀ (dim_cd_one _) hk) (c.maximum i)
    (zero_le_one.trans (c.rate i)) (pow_nonneg (zero_le_one.trans (dim_cd_one _)) _)

omit [Fintype T] [Nonempty D] in
theorem ChoiceData.one_le (c : ChoiceData T D h a ε γ u s) : 1 ≤ ChoiceMax D h γ u :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (dim_cd_one _)) (c.rate u)

omit [Fintype T] in
theorem ChoiceData.series (c : ChoiceData T D h a ε γ u s)
    {m l g : ℕ} {δ ρ : ℝ} (hd : 0 ≤ δ) (hq : δ ≤ ρ) (hr : ρ ≤ s)
    (hl : (l:ℝ) ≤ m*δ) (hg : (g:ℝ) ≤ m*ρ) :
    (DimSeries m l (Fintype.card D))^4 *
      (DimSeries m g (DimRate (Fintype.card D) (ChoiceMax D h γ u)))^2 ≤
      exp (m*ChoiceGap h a) :=
  choice_series Fintype.card_pos c.one_le hd hq (hr.trans c.cap_half.le)
    hl hg (c.entropy δ ρ hd hq hr).le

theorem choice_path (h : ℕ) (ha : 0 < a) :
    (2*(h:ℝ)+3) * ChoiceGap h a < a/4 := by
  dsimp only
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [ha,mul_nonneg (Nat.cast_nonneg h) ha.le]

end NoncommutingTargetRates
