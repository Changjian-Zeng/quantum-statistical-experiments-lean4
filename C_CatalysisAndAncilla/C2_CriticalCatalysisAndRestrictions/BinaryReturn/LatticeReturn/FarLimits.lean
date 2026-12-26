import LatticeReturn.Moments

noncomputable section
namespace LatticeReturn.Far
open Real Filter Topology

variable {M N : ℕ → ℕ} {A B : ℕ → ℝ} {α β u v : ℝ}

def center (M : ℕ → ℕ) (z : ℝ) (n : ℕ) : ℤ := ⌈(M n : ℝ)*z⌉

theorem real_top (hn : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hn

theorem centered {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (h : ∀ n, 0 ≤ R n) (M : ℕ → ℕ) (z : ℝ) :
    Tendsto (fun n => ((center M z n : ℝ) - M n*z)/R n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1 / R n) atTop (𝓝 0) := by
    simp only [one_div]
    exact hr.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · exact fun n => div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) (h n)
  exact fun n => div_le_div_of_nonneg_right
    (sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le) (h n)

theorem ratio_self (hn : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n : ℝ)/(N n : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(real_top hn).eventually (eventually_gt_atTop 0)] with n h
  exact (div_self h.ne').symm

theorem ratio_diff (hn : Tendsto N atTop atTop) (d : ℕ) :
    Tendsto (fun n => ((N n-d : ℕ) : ℝ)/(N n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => (d:ℝ)/(N n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (real_top hn)
  have e := (ratio_self hn).sub h
  rw [sub_zero] at e
  refine e.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop d)] with n h
  simp only [Nat.cast_sub h,sub_div]

theorem center_ratio (hn : Tendsto N atTop atTop)
    (hm : Tendsto (fun n => (M n : ℝ)/(N n : ℝ)) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun n => (center M z n : ℝ)/(N n : ℝ)) atTop (𝓝 z) := by
  have he := (centered (real_top hn) (fun n => Nat.cast_nonneg _) M z).add (hm.mul_const z)
  rw [zero_add,one_mul] at he
  refine he.congr (fun n => ?_)
  ring

theorem central_mass (E : Step) (hE : E.LocalLimit) (hm : Tendsto M atTop atTop) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ √(M n : ℝ) * E.mass s (M n) (center M (E.mu s) n) := by
  let c := exp (-((0:ℝ)^2) / (2 * E.variance s)) / √(2 * π * E.variance s)
  have hc : 0 < c := div_pos (exp_pos _) (sqrt_pos.mpr
    (mul_pos (mul_pos (by norm_num) pi_pos) (E.variance_pos _)))
  have ht := hE M (fun _ => s) (center M (E.mu s)) s 0 hm tendsto_const_nhds
    (centered (tendsto_sqrt_atTop.comp (real_top hm)) (fun _ => sqrt_nonneg _) _ _)
  exact ⟨c/2,half_pos hc,ht.eventually (le_mem_nhds (half_lt_self hc))⟩

theorem far_compare (hn : Tendsto N atTop atTop) (hm : Tendsto M atTop atTop)
    (le : ∀ n, M n ≤ N n) (E : Step) (hE : E.LocalLimit) (s : ℝ)
    (ha : Tendsto (fun n => A n / (N n : ℝ)) atTop (𝓝 α))
    (hb : Tendsto (fun n => B n / (N n : ℝ)) atTop (𝓝 β))
    (gap : α < β) (hv : 0 < v) :
    ∀ᶠ n in atTop, u * exp (A n) ≤
      v * E.mass s (M n) (center M (E.mu s) n) * exp (B n) := by
  obtain ⟨c,hc,hc'⟩ := central_mass E hE hm s
  obtain ⟨r,hr,hg⟩ := exists_between (sub_pos.mpr gap)
  have lim : Tendsto (fun n => √(M n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (real_top hm)
  have p : 0 < v*c*r := mul_pos (mul_pos hv hc) hr
  filter_upwards [hc',(hb.sub ha).eventually (lt_mem_nhds hg),
    lim.eventually (eventually_ge_atTop (u/(v*c*r))),lim.eventually (eventually_gt_atTop 0),
    (real_top hn).eventually (eventually_gt_atTop 0)] with n hmass hgap hu' hM hN
  change r < B n / (N n:ℝ) - A n / (N n:ℝ) at hgap
  rw [← sub_div,lt_div_iff₀ hN] at hgap
  have expBd : r * (M n : ℝ) ≤ exp (B n - A n) := by
    have mn : (M n : ℝ) ≤ (N n : ℝ) := by exact_mod_cast le n
    exact (mul_le_mul_of_nonneg_left mn hr.le).trans
      (hgap.le.trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)))
  have big := (div_le_iff₀ p).mp hu'
  apply le_of_mul_le_mul_right _ hM
  calc
    _ = u * √(M n:ℝ) * exp (A n) := by ring
    _ ≤ √(M n:ℝ) * (v*c*r) * √(M n:ℝ) * exp (A n) := by gcongr
    _ = v*c * (r * (M n:ℝ)) * exp (A n) := by
      calc
        _ = v*c * (r * (√(M n:ℝ))^2) * exp (A n) := by ring
        _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ v*c * exp (B n - A n) * exp (A n) := by gcongr
    _ = v*c * exp (B n) := by rw [mul_assoc,← exp_add,sub_add_cancel]
    _ ≤ v*(√(M n : ℝ) * E.mass s (M n) (center M (E.mu s) n)) * exp (B n) := by gcongr
    _ = _ := by ring

end LatticeReturn.Far
