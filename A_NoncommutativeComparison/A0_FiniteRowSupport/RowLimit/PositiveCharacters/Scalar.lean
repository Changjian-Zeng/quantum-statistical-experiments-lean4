import Mathlib

namespace PositiveCharacters
open Real Set

theorem scalar_linear (g : ℝ →+ ℝ) (M : ℝ)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, g t ≤ M) (x : ℝ) : g x = x*g 1 := by
  let h : ℝ →+ ℝ :=
    { toFun := fun t => g t - t*g 1
      map_zero' := by simp
      map_add' := by intro a b; rw [map_add]; ring }
  have unit : h 1 = 0 := by simp [h]
  have integer (k : ℤ) : h k = 0 := by
    have eq := map_zsmul h k (1:ℝ)
    simpa [unit] using eq
  have upper (y : ℝ) : h y ≤ M + |g 1| := by
    let t := Int.fract y
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg y,(Int.fract_lt_one y).le⟩
    have eq : h y = h t := by
      unfold t Int.fract
      rw [map_sub,integer,sub_zero]
    rw [eq]
    change g t - t*g 1 ≤ M + |g 1|
    have lo : -(t*g 1) ≤ |g 1| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    linarith only [bound t ht,lo]
  have nonpos (y : ℝ) : h y ≤ 0 := by
    by_contra! pos
    obtain ⟨n,hn⟩ := exists_nat_gt ((M + |g 1|) / h y)
    have b := upper (n • y)
    rw [map_nsmul,nsmul_eq_mul] at b
    exact ((div_lt_iff₀ pos).mp hn).not_ge b
  have e : h x = 0 := le_antisymm (nonpos x) (by simpa using nonpos (-x))
  exact sub_eq_zero.mp e

theorem scalar_power (f : ℝ → ℝ) (pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (mul : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → f (x*y) = f x * f y)
    (bounded : ∃ M : ℝ, ∀ x ∈ Icc (1:ℝ) 2, f x ≤ M) :
    ∃ a : ℝ, ∀ x : ℝ, 0 < x → f x = x ^ a := by
  obtain ⟨M,hM⟩ := bounded
  have one : f 1 = 1 := by
    apply mul_left_cancel₀ (pos 1 zero_lt_one).ne'
    simpa only [mul_one] using (mul 1 zero_lt_one 1 zero_lt_one).symm
  have hl : 0 < log 2 := log_pos (by norm_num)
  let g : ℝ →+ ℝ :=
    { toFun := fun t => log (f (exp (t*log 2)))
      map_zero' := by simp [one]
      map_add' := by
        intro t u
        rw [add_mul,exp_add,mul _ (exp_pos _) _ (exp_pos _),
          log_mul (pos _ (exp_pos _)).ne' (pos _ (exp_pos _)).ne'] }
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t ≤ log M := by
    apply log_le_log (pos _ (exp_pos _))
    apply hM
    refine ⟨one_le_exp_iff.mpr (mul_nonneg ht.1 hl.le),?_⟩
    exact (exp_le_exp.mpr (mul_le_of_le_one_left hl.le ht.2)).trans_eq
      (exp_log (by norm_num : (0:ℝ) < 2))
  refine ⟨g 1 / log 2,fun x hx => ?_⟩
  have e := scalar_linear g (log M) bound (log x/log 2)
  change log (f (exp (log x/log 2*log 2))) = _ at e
  rw [div_mul_cancel₀ _ hl.ne',exp_log hx,div_mul_eq_mul_div,mul_div_assoc] at e
  rw [rpow_def_of_pos hx,← e,exp_log (pos x hx)]

end PositiveCharacters
