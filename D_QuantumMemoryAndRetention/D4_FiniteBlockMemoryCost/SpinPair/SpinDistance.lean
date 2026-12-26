import SpinFar

noncomputable section
namespace SpinLattice
open Real Filter
set_option maxHeartbeats 1500000

theorem eventual_division {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ρ*(n:ℝ)/2 ≤ k → A/(k:ℝ) ≤ x := by
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((A/x)/(ρ/2)))] with n hn h
  intro k hk
  have kp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  rw [div_le_iff₀ kp,mul_comm,← div_le_iff₀ hx]
  exact (div_le_iff₀ (by positivity : 0 < ρ/2)).mp h |>.trans (by linarith)

theorem eventual_band_size {ρ c s a : ℝ} (hρ : 0 < ρ)
    (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ρ*(n:ℝ)/2 ≤ k →
      regularSize c s a k ∧ 1/(k:ℝ) ≤ margin c s a/2*a^2 ∧
      tubeConstant a (waveLip c s a) (margin c s a)/k ≤ margin c s a/8*a := by
  have e : 0 < margin c s a := by unfold margin waveCeiling; positivity
  let T := tubeConstant a (waveLip c s a) (margin c s a)
  filter_upwards [eventual_division hρ (show 0 < margin c s a/2*a by positivity)
      (T+waveLip c s a),
    eventual_division hρ (show 0 < margin c s a/2*a^2 by positivity) 1,
    eventual_division hρ (show 0 < margin c s a/8*a by positivity) T] with n s₁ s₂ s₃
  intro k hk
  refine ⟨?_,s₂ k hk,s₃ k hk⟩
  rw [regularSize,← mul_div_assoc,mul_one]
  exact s₁ k hk

theorem eventually_band {c s χ ρ : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hχ : 0 < χ) (hρ : 0 < ρ) :
    ∃ a > (0:ℝ), ∃ β₀ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m b i j : ℕ, ∀ β : ℝ,
      m ≤ n → n ≤ 2*m → 2*b ≤ n → β ≤ β₀ →
      let h := n-2*b
      ρ*(n:ℝ) ≤ (h:ℝ) → (i:ℝ)/h + χ ≤ s^2 →
      (j:ℝ)/h + χ ≤ (s*sqrt (1-((i:ℝ)/h+χ))-c*sqrt ((i:ℝ)/h+χ))^2 →
      ∃ u, Band c s a β n m h (shrunk n m b) i j u := by
  let a := χ/(s*c)
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < margin c s a := by unfold margin waveCeiling; positivity
  have eg := growth_pos he
  have ea : a*s*c = χ := by unfold a; field_simp
  refine ⟨a,ha,χ*ρ*growthRate (margin c s a)/6,by positivity,?_⟩
  filter_upwards [eventual_band_size hρ hc hs ha, eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(χ*ρ)))] with n size hn big
  intro m b i j β hmn hm hb hβ h h₀ h₁ h₂
  have mp : 0 < m := by omega
  have hp : 0 < (h:ℝ) := (mul_pos hρ (by positivity : 0 < (n:ℝ))).trans_le h₀
  have g : (m:ℝ)/n*h ≤ shrunk n m b := (shrink_height mp hmn hb (h:=h) rfl rfl).1
  have low : 1/2 ≤ (m:ℝ)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hm
  have l : ρ*(n:ℝ)/2 ≤ shrunk n m b := by
    linarith only [h₀,g,mul_le_mul_of_nonneg_right low hp.le]
  obtain ⟨sz,st,acc⟩ := size h (by linarith only [h₀,hp])
  let u := ⌊χ*(h:ℝ)⌋₊
  have shift : (u:ℝ) ≤ χ*h := Nat.floor_le (by positivity)
  have lt : χ*(h:ℝ) < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have up : ((i+u:ℕ):ℝ)/h ≤ (i:ℝ)/h+χ := by
    rw [Nat.cast_add,add_div]
    exact add_le_add le_rfl ((div_le_iff₀ hp).mpr shift)
  refine ⟨u,Nat.cast_pos.mp hp,sz,(size _ l).1,up.trans h₁,?_,?_,st,acc⟩
  · dsimp only
    rw [ea]
    exact h₂.trans (band_monotone hc hs hu (by positivity) h₁ ⟨by positivity,up⟩)
  · have large : 2 ≤ (n:ℝ)*(χ*ρ) :=
      (div_le_iff₀ (by positivity : 0 < χ*ρ)).mp big
    have bound : χ*ρ*(n:ℝ)/2 ≤ u := by
      linarith only [large,lt,mul_le_mul_of_nonneg_left h₀ hχ.le]
    linarith only [mul_le_mul_of_nonneg_right bound eg.le,
      mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) n)]

end SpinLattice
