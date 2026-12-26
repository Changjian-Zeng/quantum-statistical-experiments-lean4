import LatticeReturn.Near
import LatticeReturn.FarMain
noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius Set
set_option maxHeartbeats 1300000

variable {C D : Step} {J : ℝ} {N : ℕ → ℕ} {j L : ℕ → ℤ} {r θ : ℝ}

def Middle (C D : Step) (J : ℝ) (d : ℕ) : Prop :=
  ∀ (N : ℕ → ℕ) (a : ℕ → ℤ), Tendsto N atTop atTop →
    Tendsto (fun n => (a n : ℝ)/(N n:ℝ)) atTop (𝓝 0) →
    Tendsto (fun n => (a n : ℝ)/√(N n:ℝ)) atTop atTop →
    ∀ᶠ n in atTop, C.W (N n) (a n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (a n)

theorem scaled_zero (hn : Tendsto N atTop atTop)
    (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n => (L n:ℝ)/(N n:ℝ)) atTop (𝓝 0) := by
  refine (hl.div_atTop (tendsto_sqrt_atTop.comp (Far.real_top hn))).congr fun n => ?_
  simp only [Function.comp_apply]
  simp [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt]

theorem add_shifts {d : ℕ}
    (l : ∀ᶠ n in atTop, C.W (N n) (j n-L n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (j n-L n))
    (p : ∀ᶠ n in atTop, C.W (N n) (j n+L n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (j n+L n)) :
    ∀ᶠ n in atTop, C.S (N n) (L n) (j n) ≤ exp ((d:ℝ)*J) * D.S (N n-d) (L n) (j n) := by
  filter_upwards [l,p] with n h₁ h₂
  rw [Step.S, Step.S,mul_add]
  exact add_le_add h₁ h₂

theorem outside (h : Contact C D J) (lc : C.LocalLimit) (ld : D.LocalLimit) (d : ℕ)
    (hn : Tendsto N atTop atTop) (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 θ))
    (hl : Tendsto (fun n => (L n:ℝ)/(N n:ℝ)) atTop (𝓝 0)) (hp : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ n in atTop, C.S (N n) (L n) (j n) ≤ exp ((d:ℝ)*J) * D.S (N n-d) (L n) (j n) := by
  apply add_shifts
  · exact far h lc ld d N (fun n => j n-L n) θ hn
      (by simpa only [Int.cast_sub, sub_zero, sub_div] using hj.sub hl) hp hu
  · exact far h lc ld d N (fun n => j n+L n) θ hn
      (by simpa only [Int.cast_add, add_zero, add_div] using hj.add hl) hp hu

theorem transition {d : ℕ} (mid : Middle C D J d)
    (hn : Tendsto N atTop atTop) (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
    (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r))
    (hx : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, C.S (N n) (L n) (j n) ≤ exp ((d:ℝ)*J) * D.S (N n-d) (L n) (j n) := by
  have h₀ := scaled_zero hn hl
  apply add_shifts
  · apply mid N (fun n => j n-L n) hn
    · simpa only [Int.cast_sub,sub_zero,sub_div] using hj.sub h₀
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_neg, add_div, neg_div, sub_eq_add_neg] using hx.atTop_add hl.neg
  · apply mid N (fun n => j n+L n) hn
    · simpa only [Int.cast_add,add_zero,add_div] using hj.add h₀
    simpa only [Int.cast_add,add_div] using hx.atTop_add hl

theorem inner (lc : C.LocalLimit) (bc : C.LocalBound)
    (ld : D.LocalLimit) (bd : D.LocalBound) (d : ℕ) (mid : Middle C D J d)
    (cmp : Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J))
    (hn : Tendsto N atTop atTop) (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
    (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r))
    (hj0 : ∀ n, 0 ≤ j n) :
    ∃ n, C.S (N n) (L n) (j n) ≤ exp ((d:ℝ)*J) * D.S (N n-d) (L n) (j n) := by
  let x := fun n => (j n:ℝ)/√(N n:ℝ)
  by_cases hx : Tendsto x atTop atTop
  · exact (transition mid hn hj hl hx).exists
  rw [tendsto_atTop] at hx
  push Not at hx
  obtain ⟨B,hB⟩ := hx
  have t : ∃ᶠ n in atTop, x n ∈ Icc 0 B := by
    apply hB.mono
    intro n h
    exact ⟨div_nonneg (by exact_mod_cast hj0 n) (sqrt_nonneg _),h.le⟩
  obtain ⟨z,_,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq' t
  have htop := hφ.tendsto_atTop
  obtain ⟨n,n₀⟩ := (center_comparison (N:=N ∘ φ) (j:=j ∘ φ) (L:=L ∘ φ) lc bc ld bd d
    (hn.comp htop) lim (hl.comp htop) cmp).exists
  exact ⟨φ n,n₀⟩

theorem zones (h : Contact C D J) (lc : C.LocalLimit) (bc : C.LocalBound)
    (ld : D.LocalLimit) (bd : D.LocalBound) (d : ℕ) (mid : Middle C D J d)
    (cmp : Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J))
    (hn : Tendsto N atTop atTop) (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r))
    (hj0 : ∀ n, 0 ≤ j n) (hj1 : ∀ n, j n ≤ ((N n-d:ℕ):ℤ) + L n) :
    ∃ n, C.S (N n) (L n) (j n) ≤ exp ((d:ℝ)*J) * D.S (N n-d) (L n) (j n) := by
  let y := fun n => (j n:ℝ)/(N n:ℝ)
  let z := fun n => ((N n-d:ℕ):ℝ)/(N n:ℝ) + (L n:ℝ)/(N n:ℝ)
  have le : ∀ n, y n ≤ z n := by
    intro n
    unfold y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj1 n) (Nat.cast_nonneg _)
  have up : Tendsto z atTop (𝓝 1) := by
    simpa only [add_zero] using (Far.ratio_diff hn d).add (scaled_zero hn hl)
  have t : ∀ᶠ n in atTop, y n ∈ Icc 0 2 := by
    filter_upwards [up.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with n h
    exact ⟨div_nonneg (by exact_mod_cast hj0 n) (Nat.cast_nonneg _),(le n).trans h.le⟩
  obtain ⟨θ,hθ,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq' t.frequently
  have top := hφ.tendsto_atTop
  have hθ' := le_of_tendsto_of_tendsto' lim (up.comp top) (fun n => le (φ n))
  rcases hθ.1.eq_or_lt with e|p
  · subst θ
    obtain ⟨n,ok⟩ := inner (N:=N ∘ φ) (j:=j ∘ φ) (L:=L ∘ φ) lc bc ld bd d mid cmp
      (hn.comp top) lim (hl.comp top) (fun n => hj0 _)
    exact ⟨φ n,ok⟩
  obtain ⟨n,ok⟩ := (outside (N:=N ∘ φ) (j:=j ∘ φ) (L:=L ∘ φ) h lc ld d (hn.comp top) lim
    ((scaled_zero hn hl).comp top) p hθ').exists
  exact ⟨φ n,ok⟩

theorem integer_bounds (h : Contact C D J) (lc : C.LocalLimit) (bc : C.LocalBound)
    (ld : D.LocalLimit) (bd : D.LocalBound) (d : ℕ) (mid : Middle C D J d)
    (r : ℝ) (_hr : 0 < r) (cmp : Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J)) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, 0 ≤ j → j ≤ ((n-d : ℕ) : ℤ) + nearest (r*√(n:ℝ)) →
      C.S n (nearest (r*√(n:ℝ))) j ≤ exp ((d:ℝ)*J) * D.S (n-d) (nearest (r*√(n:ℝ))) j := by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push Not at bad
  choose M hb a h₀ h₁ h₂ using bad
  have top : Tendsto M atTop atTop := tendsto_atTop_mono hb tendsto_id
  obtain ⟨i,hi⟩ := zones (j:=a) (L:=fun n => nearest (r*√(M n:ℝ))) h lc bc ld bd d mid cmp
    top (rounded_limit top r) h₀ h₁
  exact (h₂ i).not_ge hi
end LatticeReturn
