import ArcResult

noncomputable section
namespace ArcOrder

theorem loss_mono {D K : Type} [Fintype D] [Fintype K] {n d e : ℕ} {q : ℝ}
    (hq : 0 < q) (hd : Fintype.card D ≤ (n+1)^d) (he : Fintype.card K ≤ (n+1)^e) :
    (Fintype.card D : ℝ) * ((Fintype.card K : ℝ)^2) ^ q ≤
      ((n : ℝ)+1)^d * ((((n : ℝ)+1)^e)^2) ^ q := by
  have x : (Fintype.card D : ℝ) ≤ ((n : ℝ)+1)^d := by exact_mod_cast hd
  have y : (Fintype.card K : ℝ) ≤ ((n : ℝ)+1)^e := by exact_mod_cast he
  exact mul_le_mul x (Real.rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) y 2) hq.le) (by positivity) (by positivity)

theorem power_loss {x y q : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (d e : ℕ)
    (h : ∀ n : ℕ, x^n ≤ ((n : ℝ)+1)^d * ((((n : ℝ)+1)^e)^2) ^ q * y^n) :
    x ≤ y := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖q‖
  rw [Real.norm_of_nonneg hq.le] at hk
  apply CircleLimits.remove_power hx.le hy (C := 1) one_pos (d + e*2*k)
  intro n _
  refine (h n).trans ?_
  rw [one_mul, pow_add, pow_mul _ (e * 2) k, pow_mul _ e 2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (pow_nonneg hy.le n)
  have a : 1 ≤ ((n : ℝ)+1) := by simp
  have b : 1 ≤ ((((n : ℝ)+1)^e)^2) := one_le_pow₀ (one_le_pow₀ a)
  exact (Real.rpow_le_rpow_of_exponent_le b hk.le).trans_eq (Real.rpow_natCast _ k)

end ArcOrder
#print axioms ArcOrder.loss_mono
#print axioms ArcOrder.power_loss
