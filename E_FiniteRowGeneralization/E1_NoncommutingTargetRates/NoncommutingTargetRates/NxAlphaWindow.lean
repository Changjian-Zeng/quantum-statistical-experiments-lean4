import NxAlphaScale

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

structure AlphaWindow (h : ℕ) (μ C α τ : ℝ) (m l K g : ℕ) : Prop where
  pos : 0 < K
  half : 2*K ≤ m
  low : α*m/2 ≤ (K:ℝ)
  high : (K:ℝ) ≤ α*m
  test : α*m/8 ≤ ((K/3:ℕ):ℝ)
  rare : l < K/3
  fit : K/3 + g ≤ K
  cost : C*((l:ℝ)+1) ≤ K
  exclusion : (h:ℝ)*l ≤ μ*((K/3:ℕ):ℝ)/2
  width : (l:ℝ) ≤ τ*((m-K:ℕ):ℝ)

theorem alpha_width (h : ℕ) (hu : 0 < μ) (ha : 0 < α) (hc : 0 ≤ C) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < τ/2 ∧ δ < α/16 ∧ C*δ ≤ α/16 ∧ (h:ℝ)*δ ≤ μ*α/16 := by
  let a := min (τ/2) (α/16)
  let b := min (α/16/(C+1)) (μ*α/16/((h:ℝ)+1))
  let s := min a b
  have hs : 0 < s := by unfold s a b; positivity
  have hl := (half_lt_self hs).trans_le (show s ≤ a from min_le_left _ _)
  have hr := (half_lt_self hs).trans_le (show s ≤ b from min_le_right _ _)
  refine ⟨s/2,half_pos hs,hl.trans_le (min_le_left _ _),hl.trans_le (min_le_right _ _),
    ?_,?_⟩
  · have hy := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp
      (hr.trans_le (min_le_left _ _))
    linarith only [hs,hy]
  have hy := (lt_div_iff₀ (show 0 < (h:ℝ)+1 by positivity)).mp
    (hr.trans_le (min_le_right _ _))
  linarith only [hs,hy]

theorem alpha_floor (ha : 0 < α) (ha' : α < 1/2) (hl : 12 ≤ α*m)
    (hk : K = ⌊α*m⌋₊) :
    0 < K ∧ 2*K ≤ m ∧ α*m/2 ≤ (K:ℝ) ∧ (K:ℝ) ≤ α*m ∧ α*m/8 ≤ ((K/3:ℕ):ℝ) := by
  have hk' : (K:ℝ) ≤ α*m := hk.symm ▸ Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg _))
  have hj : α*m < (K:ℝ)+1 := hk.symm ▸ Nat.lt_floor_add_one _
  have hu : (K:ℝ) ≤ 3*((K/3:ℕ):ℝ)+2 := by
    exact_mod_cast (show K ≤ 3*(K/3)+2 by omega)
  refine ⟨?_,?_,by linarith only [hj,hl],hk',by linarith only [hj,hl,hu]⟩
  · exact_mod_cast (show 0 < (K:ℝ) by linarith only [hj,hl])
  exact_mod_cast (show 2*(K:ℝ) ≤ m by
    linarith only [hk',mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg (α:=ℝ) m)])

theorem alpha_window (hu : 0 < μ) (ha : 0 < α) (ha' : α < 1/2) (hc : 0 ≤ C)
    (ht : 0 < τ) (hd : δ < τ/2) (hd' : δ < α/16) (hdc : C*δ ≤ α/16)
    (hdh : (h:ℝ)*δ ≤ μ*α/16) (hm : 12 ≤ α*m) (hm' : C+1 ≤ α*m/16)
    (hk : K = ⌊α*m⌋₊) (hg : g = ⌈C*((l:ℝ)+1)⌉₊) (hl : (l:ℝ) ≤ δ*m) :
    AlphaWindow h μ C α τ m l K g := by
  obtain ⟨hp,hf,hw,hv,hs⟩ := alpha_floor ha ha' hm hk
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hx : C*((l:ℝ)+1)+1 ≤ α*m/8 := by
    linarith only [mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_right hdc hn,hm']
  have hy : (g:ℝ) < C*((l:ℝ)+1)+1 := hg.symm ▸ Nat.ceil_lt_add_one (by positivity)
  have hz : (m:ℝ) ≤ 2*((m-K:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 2*(m-K) by omega)
  refine ⟨hp,hf,hw,hv,hs,?_,?_,by linarith only [hx,hw,hm],?_,?_⟩
  · exact_mod_cast (show (l:ℝ) < ((K/3:ℕ):ℝ) by
      linarith only [hs,hm,hl,mul_le_mul_of_nonneg_right hd'.le hn])
  · have hv' : g ≤ K/3 := by exact_mod_cast (hy.le.trans (hx.trans hs))
    omega
  · linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h),
      mul_le_mul_of_nonneg_right hdh hn,mul_le_mul_of_nonneg_left hs hu.le]
  linarith only [hl,mul_le_mul_of_nonneg_right hd.le hn,mul_le_mul_of_nonneg_left hz ht.le]

end NoncommutingTargetRates
