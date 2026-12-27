import NxAlphaBounds

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

theorem alpha_parameters (d h : ℕ) (hd : 0 < d) (hu : 0 < μ)
    (hc : 0 ≤ C) (hp : 0 < ρ) :
    ∃ α r : ℝ, 0 < α ∧ α < 1/2 ∧ α < ρ ∧ 0 < r ∧ r < ρ ∧
    ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
      AlphaBounds d h μ C ρ r τ m l ⌊α*m⌋₊ ⌈C*((l:ℝ)+1)⌉₊ := by
  obtain ⟨α,ha,ha',ha'',hw⟩ := alpha_scale hp
  obtain ⟨r,hr,hr',hq,hx⟩ := alpha_recursion d hp ha hu
  refine ⟨α,r,ha,ha',by linarith only [hp,ha''],hr,by linarith only [hp,hr'],?_⟩
  intro τ ht
  obtain ⟨δ,hd',ht',hy,hC,hh⟩ := alpha_width h hu ha hc ht
  refine ⟨δ,hd',ht'.trans (half_lt_self ht),?_⟩
  filter_upwards [alpha_eventual h hu ha,eventually_ge_atTop ⌈12/α⌉₊,
    eventually_ge_atTop ⌈16*(C+1)/α⌉₊] with m he hm hm'
  have hl : 12 ≤ α*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  have hz : C+1 ≤ α*m/16 := by
    have hv := (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm'))
    linarith only [hv]
  intro l hs
  exact alpha_bounds hd hu ha ha'' hw hr hr' hq hx hl he
    (alpha_window hu ha ha' hc ht ht' hy hC hh hl hz rfl rfl hs)

theorem AlphaBounds.child_length {g₀ N : ℕ} (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (hm : 2*N ≤ m) (hs : s ≤ K) : N ≤ m-s := by
  have := w.half
  omega

theorem AlphaBounds.selector_degree {g₀ : ℕ} (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (F : CountSelector (Fin m) m K g₀ (C*((l:ℝ)+1)) μ) (hg : (g:ℝ) ≤ r*m) :
    ((K+2*(K+F.d)+2+g₀+3*g:ℕ):ℝ) ≤ ρ*m :=
  w.degree F.cap hg

theorem AlphaBounds.shared_degree {g₀ : ℕ} (w : AlphaBounds d h μ C ρ r τ m l K g₀)
    (F : CountSelector (Fin m) m K g₀ (C*((l:ℝ)+1)) μ)
    (hg : (g:ℝ) ≤ r*((m-s:ℕ):ℝ)) :
    ((K+2*(K+F.d)+2+g₀+3*g:ℕ):ℝ) ≤ ρ*m :=
  w.selector_degree F (hg.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le _ _)) w.recursive.le))

end NoncommutingTargetRates
