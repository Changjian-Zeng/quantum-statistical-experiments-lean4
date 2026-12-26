import SymmetricReturn.WindowZones

noncomputable section
namespace SymmetricReturn
open LatticeReturn Real Filter Topology Set
set_option maxHeartbeats 1200000

variable {m d : ℕ} {C D : Step} {J A : ℝ} {N : ℕ → ℕ} {j : ℕ → ℤ}

theorem window_scale (hn : Tendsto N atTop atTop) (A : ℝ) :
    Tendsto (fun n => (A * √(N n:ℝ)+1)/(N n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => √(N n:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp (Far.real_top hn)
  have p : Tendsto (fun n => A/√(N n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have q : Tendsto (fun n => (1:ℝ)/(N n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Far.real_top hn)
  have h := p.add q
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(Far.real_top hn).eventually (eventually_gt_atTop 0)] with n hp
  rw [add_div]
  congr 1
  rw [div_eq_div_iff (sqrt_pos.mpr hp).ne' hp.ne', mul_assoc, Real.mul_self_sqrt hp.le]

theorem window_zones (P : Profile m) (h : Contact C D J)
    (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J))
    (hn : Tendsto N atTop atTop) (hj0 : ∀ n, 0 ≤ j n)
    (hj1 : ∀ n, (j n:ℝ) ≤ ((N n-d:ℕ):ℝ) + (A * √(N n:ℝ)+1)) :
    ∃ n, P.sumAt C (N n) (N n) (j n) ≤
      exp ((d:ℝ)*J) * P.sumAt D (N n) (N n-d) (j n) := by
  let y := fun n => (j n:ℝ)/(N n:ℝ)
  let z := fun n => ((N n-d:ℕ):ℝ)/(N n:ℝ) + (A * √(N n:ℝ)+1)/(N n:ℝ)
  have le : ∀ n, y n ≤ z n := by
    intro n
    unfold y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hj1 n) (Nat.cast_nonneg _)
  have up : Tendsto z atTop (𝓝 1) := by
    simpa only [add_zero] using (Far.ratio_diff hn d).add (window_scale hn A)
  have t : ∀ᶠ n in atTop, y n ∈ Icc 0 2 := by
    filter_upwards [up.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with n h
    exact ⟨div_nonneg (by exact_mod_cast hj0 n) (Nat.cast_nonneg _),(le n).trans h.le⟩
  obtain ⟨θ,hθ,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq' t.frequently
  have top := hφ.tendsto_atTop
  have hθ' := le_of_tendsto_of_tendsto' lim (up.comp top) (fun n => le (φ n))
  rcases hθ.1.eq_or_lt with e|p
  · subst θ
    obtain ⟨n,ok⟩ := window_inner (N:=N ∘ φ) (j:=j ∘ φ) P h cmp
      (hn.comp top) lim (fun n => hj0 _)
    exact ⟨φ n,ok⟩
  obtain ⟨n,ok⟩ := (window_far (N:=N ∘ φ) (j:=j ∘ φ) P h d
    (hn.comp top) lim p hθ').exists
  exact ⟨φ n,ok⟩

theorem tests_eventually (P : Profile m) (h : Contact C D J) (_hb : P.bound A)
    (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J)) :
    ∀ᶠ n in atTop, P.tests C D J A d n := by
  by_contra bad
  simp only [Profile.tests] at bad
  rw [not_eventually,frequently_atTop] at bad
  push Not at bad
  choose M hb a h₀ h₁ h₂ using bad
  have top : Tendsto M atTop atTop := tendsto_atTop_mono hb tendsto_id
  obtain ⟨i,hi⟩ := window_zones (j:=a) P h cmp top h₀ h₁
  exact (h₂ i).not_ge hi

end SymmetricReturn
