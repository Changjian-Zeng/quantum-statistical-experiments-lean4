import SymmetricReturn.WindowCenter

noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius Real Filter Topology Set
set_option maxHeartbeats 1200000

variable {m d : ℕ} {C D : Step} {J θ : ℝ} {N : ℕ → ℕ} {j : ℕ → ℤ}

theorem window_sum (P : Profile m)
    (point : ∀ i, ∀ᶠ n in atTop, C.W (N n) (j n - P.shift (N n) i) ≤
      exp ((d:ℝ)*J) * D.W (N n-d) (j n - P.shift (N n) i)) :
    ∀ᶠ n in atTop, P.sumAt C (N n) (N n) (j n) ≤
      exp ((d:ℝ)*J) * P.sumAt D (N n) (N n-d) (j n) := by
  filter_upwards [eventually_all.mpr point] with n h
  rw [Profile.sumAt,Profile.sumAt,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

theorem window_far (P : Profile m) (h : Contact C D J) (d : ℕ)
    (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 θ)) (hp : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ n in atTop, P.sumAt C (N n) (N n) (j n) ≤
      exp ((d:ℝ)*J) * P.sumAt D (N n) (N n-d) (j n) := by
  apply window_sum
  intro i
  have hl := scaled_zero (L:= fun n => P.shift (N n) i) hn (rounded_limit hn (P.y i))
  exact far h C.local_limit D.local_limit d N (fun n => j n-P.shift (N n) i) θ hn
    (by simpa only [Int.cast_sub, sub_zero, sub_div] using hj.sub hl) hp hu

theorem window_middle (P : Profile m) (h : Contact C D J) (d : ℕ)
    (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
    (hx : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, P.sumAt C (N n) (N n) (j n) ≤
      exp ((d:ℝ)*J) * P.sumAt D (N n) (N n-d) (j n) := by
  apply window_sum
  intro i
  have hl : Tendsto (fun n => (P.shift (N n) i:ℝ)/√(N n:ℝ)) atTop (𝓝 (P.y i)) :=
    rounded_limit hn (P.y i)
  apply middle h d N (fun n => j n - P.shift (N n) i) hn
  · simpa only [Int.cast_sub, sub_zero, sub_div] using hj.sub (scaled_zero hn hl)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_neg, add_div, neg_div, sub_eq_add_neg]
    using hx.atTop_add hl.neg

theorem window_inner (P : Profile m) (h : Contact C D J)
    (cmp : P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J))
    (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/(N n:ℝ)) atTop (𝓝 0)) (hj0 : ∀ n, 0 ≤ j n) :
    ∃ n, P.sumAt C (N n) (N n) (j n) ≤
      exp ((d:ℝ)*J) * P.sumAt D (N n) (N n-d) (j n) := by
  let x := fun n => (j n:ℝ)/√(N n:ℝ)
  by_cases hx : Tendsto x atTop atTop
  · exact (window_middle P h d hn hj hx).exists
  rw [tendsto_atTop] at hx
  push Not at hx
  obtain ⟨B,hB⟩ := hx
  have t : ∃ᶠ n in atTop, x n ∈ Icc 0 B := by
    apply hB.mono
    intro n h
    exact ⟨div_nonneg (by exact_mod_cast hj0 n) (sqrt_nonneg _),h.le⟩
  obtain ⟨z,_,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq' t
  obtain ⟨n,n₀⟩ := (window_center (N:=N ∘ φ) (j:=j ∘ φ) P d
    (hn.comp hφ.tendsto_atTop) lim cmp).exists
  exact ⟨φ n,n₀⟩

end SymmetricReturn
