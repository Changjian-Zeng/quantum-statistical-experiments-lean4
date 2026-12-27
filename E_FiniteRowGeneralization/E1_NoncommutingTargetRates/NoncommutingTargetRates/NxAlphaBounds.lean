import NxAlphaWindow

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

variable {g₀ : ℕ}

structure AlphaBounds (d h : ℕ) (μ C ρ r τ : ℝ) (m l K g₀ : ℕ) : Prop where
  recursive : 0 < r
  pos : 0 < K
  half : 2*K ≤ m
  rare : l < K/3
  fit : K/3 + g₀ ≤ K
  cost : C*((l:ℝ)+1) ≤ K
  exclusion : (h:ℝ)*l ≤ μ*((K/3:ℕ):ℝ)/2
  width : (l:ℝ) ≤ τ*((m-K:ℕ):ℝ)
  small : ∀ {n s g b B : ℕ} {η : ℝ}, n ≤ m → K/3 ≤ s → (g:ℝ) ≤ r*m →
    (b:ℝ) ≤ r*m → B ≤ d^b → η ≤ exp (-μ*s/8) → AlphaSmall d h n s g B μ η
  degree : ∀ {t g : ℕ}, (t:ℝ) ≤ 1400 * √((m:ℝ)*K) * ScaleLog m K → (g:ℝ) ≤ r*m →
    ((K+2*(K+t)+2+g₀+3*g:ℕ):ℝ) ≤ ρ*m
  supply : ∀ {g b : ℕ}, (g:ℝ) ≤ r*m → (b:ℝ) ≤ r*m →
    ((K+b+2*g:ℕ):ℝ) ≤ ρ*m ∧ ((3*g:ℕ):ℝ) ≤ ρ*m

theorem alpha_bounds (hd : 0 < d) (hu : 0 < μ) (ha : 0 < α)
    (hp : α < ρ/32) (hc : 1400*√α*log (2*exp 1/α) < ρ/8)
    (hr : 0 < r) (hr' : r < ρ/16) (hq : r < 1/4) (hx : AlphaGrowth d r < μ*α/128)
    (hm : 12 ≤ α*m) (he : 8*(h:ℝ) ≤ exp (m*(μ*α/128)))
    (w : AlphaWindow h μ C α τ m l K g₀) : AlphaBounds d h μ C ρ r τ m l K g₀ := by
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hK : α*m ≤ ρ/32*m := mul_le_mul_of_nonneg_right hp.le hn
  have hg : r*m ≤ ρ/16*m := mul_le_mul_of_nonneg_right hr'.le hn
  have hk : K ≤ m := by have := w.half; omega
  have hz : (g₀:ℝ) ≤ K := by exact_mod_cast (show g₀ ≤ K by have := w.fit; omega)
  refine ⟨hr,w.pos,w.half,w.rare,w.fit,w.cost,w.exclusion,w.width,?_,?_,?_⟩
  · intro n s g b B η hn hs
    exact alpha_small hd hn hu hr.le hq.le hx.le he (w.test.trans (Nat.cast_le.mpr hs))
  · intro t g ht h
    have hw := ht.trans (alpha_cap ha hc.le w.pos hk w.low w.high)
    push_cast
    linarith only [w.high,hK,hg,hz,hm,hw,h]
  intro g b h h'
  push_cast
  constructor <;> linarith only [w.high,hK,hg,hm,h,h']

theorem AlphaBounds.selector (w : AlphaBounds d h μ C ρ r τ m l K g₀) (hu : μ ≤ 1) :
    Nonempty (CountSelector (Fin m) m K g₀ (C*((l:ℝ)+1)) μ) :=
  count_selector w.pos w.half w.fit (Fintype.card_fin m) w.cost hu

theorem AlphaBounds.child (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (ht : 0 ≤ τ) (hs : s ≤ K) : (l:ℝ) ≤ τ*((m-s:ℕ):ℝ) :=
  w.width.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le_sub_left hs m)) ht)

theorem AlphaBounds.hit (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (hu : 0 ≤ μ) (hs : K/3 ≤ s) : (h:ℝ)*l ≤ μ*s/2 :=
  w.exclusion.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hu) (by norm_num))

theorem AlphaBounds.shared (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (hs : K/3 ≤ s) (hg : (g:ℝ) ≤ r*((m-s:ℕ):ℝ))
    (he : η ≤ exp (-μ*s/8)) : AlphaSmall d h (m-s) s g 1 μ η := by
  have hr := mul_nonneg w.recursive.le (Nat.cast_nonneg (α:=ℝ) m)
  have hm := hg.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le _ _)) w.recursive.le)
  exact w.small (Nat.sub_le _ _) hs hm (by simpa using hr : ((0:ℕ):ℝ) ≤ r*m)
    (by simp) he

theorem AlphaBounds.supplied (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (hg : (g:ℝ) ≤ r*m) (hb : (b:ℝ) ≤ r*m) :
    AlphaSmall d h m K g (d^b) μ 0 :=
  w.small (le_refl _) (Nat.div_le_self _ _) hg hb (le_refl _) (exp_pos _).le

end NoncommutingTargetRates
