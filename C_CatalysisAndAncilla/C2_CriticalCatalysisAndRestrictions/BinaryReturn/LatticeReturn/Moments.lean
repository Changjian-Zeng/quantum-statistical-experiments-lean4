import LatticeReturn.Core
noncomputable section
namespace LatticeReturn.Step
open Real Filter Topology
variable (E : Step)

theorem variance_pos (t : ℝ) : 0 < E.variance t := by
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (E.prob_pos t i).le (sq_nonneg _)
  obtain ⟨i,hi⟩ := E.zero
  obtain ⟨j,hj⟩ := E.one
  by_cases he : E.mu t = 0
  · exact ⟨j, Finset.mem_univ _, mul_pos (E.prob_pos _ _) (by simp [hj,he])⟩
  exact ⟨i, Finset.mem_univ _, mul_pos (E.prob_pos _ _) (sq_pos_of_ne_zero (by simpa [hi]))⟩

theorem mass_nonneg (t : ℝ) (n : ℕ) (a : ℤ) : 0 ≤ E.mass t n a := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact Finset.prod_nonneg (fun i _ => (E.prob_pos t _).le)
  exact le_rfl

theorem Z_cont : Continuous E.Z := by unfold Z; fun_prop
theorem G_cont : Continuous E.G := E.Z_cont.log (fun t => (E.Z_pos t).ne')
theorem prob_continuous (i : E.I) : Continuous (fun t => E.prob t i) := by
  unfold prob
  apply Continuous.div _ E.Z_cont (fun t => (E.Z_pos t).ne')
  exact continuous_const.mul (continuous_id.mul continuous_const).rexp
theorem mu_cont : Continuous E.mu :=
  continuous_finsetSum _ fun i _ => (E.prob_continuous i).mul continuous_const
theorem variance_cont : Continuous E.variance :=
  continuous_finsetSum _ fun i _ => (E.prob_continuous i).mul
    ((continuous_const.sub E.mu_cont).pow 2)

@[simp] theorem mu_zero : E.mu 0 = 0 := by
  have h := Equiv.sum_comp E.symm (fun i => E.p i * (E.l i : ℝ))
  simp only [E.symm_p,E.symm_l,Int.cast_neg,mul_neg,Finset.sum_neg_distrib] at h
  simp only [mu,prob_zero]
  linarith

theorem Z_deriv (t : ℝ) : HasDerivAt E.Z (E.mu t * E.Z t) t := by
  have h : E.mu t * E.Z t = ∑ i, E.p i * (exp (t * (E.l i : ℝ)) * (1 * (E.l i : ℝ))) := by
    unfold mu prob
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (E.Z_pos t).ne'
    field_simp
  rw [h]
  exact HasDerivAt.fun_sum fun i _ =>
    (((hasDerivAt_id' t).mul_const (E.l i : ℝ)).exp).const_mul (E.p i)

theorem G_deriv (t : ℝ) : HasDerivAt E.G (E.mu t) t := by
  unfold G
  simpa only [mul_div_cancel_right₀ _ (E.Z_pos t).ne'] using
    (E.Z_deriv t).log (E.Z_pos t).ne'

theorem prob_deriv (i : E.I) (t : ℝ) :
    HasDerivAt (fun x => E.prob x i) (E.prob t i * ((E.l i : ℝ) - E.mu t)) t := by
  have h := ((((hasDerivAt_id' t).mul_const (E.l i : ℝ)).exp).const_mul (E.p i)).div
    (E.Z_deriv t) (E.Z_pos t).ne'
  convert h using 1
  · rfl
  unfold prob
  have := (E.Z_pos t).ne'
  field_simp

theorem mu_deriv (t : ℝ) : HasDerivAt E.mu (E.variance t) t := by
  have e : E.variance t = ∑ i, E.prob t i * ((E.l i : ℝ) - E.mu t) * (E.l i : ℝ) := by
    calc
      _ = ∑ i, (E.prob t i * ((E.l i : ℝ) - E.mu t) * (E.l i : ℝ) -
          (E.prob t i * (E.l i : ℝ)) * E.mu t + E.prob t i * E.mu t ^ 2) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
          ← Finset.sum_mul, E.prob_sum]
        change _ - E.mu t * E.mu t + 1 * E.mu t ^ 2 = _
        ring
  rw [e]
  exact HasDerivAt.fun_sum fun i _ => (E.prob_deriv i t).mul_const _

theorem mu_strict : StrictMono E.mu := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(E.mu_deriv t).deriv]
  exact E.variance_pos t

theorem mu_high (h : ∃ i, 1 < E.l i) : ∃ t, 1 < E.mu t := by
  obtain ⟨i,hi⟩ := h
  have hx : 0 < (E.l i : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hi)
  obtain ⟨b,hb⟩ := exists_gt (max 0 (-log (E.p i) / ((E.l i : ℝ)-1)))
  obtain ⟨bp,bl⟩ := max_lt_iff.mp hb
  have il := (div_lt_iff₀ hx).mp bl
  have z : E.p i * exp (b * (E.l i : ℝ)) ≤ E.Z b :=
    Finset.single_le_sum (f := fun j => E.p j * exp (b * (E.l j : ℝ)))
      (fun j _ => (mul_pos (E.pos j) (exp_pos _)).le) (Finset.mem_univ i)
  have g := Real.log_le_log (mul_pos (E.pos i) (exp_pos _)) z
  rw [Real.log_mul (E.pos i).ne' (exp_pos _).ne', Real.log_exp] at g
  obtain ⟨x,_,e⟩ := exists_hasDerivAt_eq_slope E.G E.mu bp E.G_cont.continuousOn
    (fun t _ => E.G_deriv t)
  refine ⟨x, ?_⟩
  rw [e, E.G_zero,sub_zero,sub_zero, lt_div_iff₀ bp]
  unfold G
  linarith

end LatticeReturn.Step
