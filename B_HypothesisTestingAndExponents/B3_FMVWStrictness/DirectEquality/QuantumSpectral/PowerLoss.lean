import QuantumSpectral.Splitting

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {J I : Type} [Fintype J] [Fintype I]

theorem split_div_le {x b y : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hby : b ≤ y) (hzero : b = 0 → x = 0) (hh : 0 < h) :
    x / y ^ h ≤ x / b ^ h := by
  rcases hb.eq_or_lt with e|e
  · rw [hzero e.symm,zero_div,zero_div]
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos e _)
    (Real.rpow_le_rpow hb hby hh.le)

/-- A grouped estimate that needs no lower bound on the nonzero weights. -/
theorem split_row_estimate [Nonempty J] (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x)
    (z : J → ℝ) (hz : ∀ j, 0 ≤ z j)
    (upper : x ≤ (Fintype.card J : ℝ) * ∑ j, z j) :
    x ^ p ≤ ((Fintype.card J : ℝ) ^ 2) ^ p * ∑ j, (z j) ^ p := by
  obtain ⟨k,hk,b⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have s : ∑ j, z j ≤ (Fintype.card J : ℝ) * z k := by
    simpa only [Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_card_nsmul
      Finset.univ z (z k) b
  have v := upper.trans (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _))
  rw [← mul_assoc,← pow_two] at v
  have l := Real.rpow_le_rpow hx v hp.le
  rw [Real.mul_rpow (sq_nonneg _) (hz _)] at l
  exact l.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => z j ^ p)
      (fun j _ => Real.rpow_nonneg (hz j) p) hk) (Real.rpow_nonneg (sq_nonneg _) _))

theorem split_table_estimate [Nonempty J] (hp : 0 < p)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (z : I × J → ℝ) (hz : ∀ a, 0 ≤ z a)
    (upper : ∀ i, x i ≤ (Fintype.card J : ℝ) * ∑ j, z (i,j))
    (cap : ∑ a, z a ^ p ≤ 1) :
    ∑ i, x i ^ p ≤ ((Fintype.card J : ℝ) ^ 2) ^ p := by
  rw [Fintype.sum_prod_type] at cap
  refine (Finset.sum_le_sum (fun i _ => split_row_estimate hp (hx i)
    (fun j => z (i,j)) (fun j => hz _) (upper i))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (sq_nonneg _) p) cap

open Filter Topology

theorem tensor_polynomial_remove {a t : ℝ}
    (cap : ∀ n : ℕ, a ^ n ≤ ((n : ℝ) + 1) ^ t) : a ≤ 1 := by
  by_contra! big
  have ap : 0 < a := zero_lt_one.trans big
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have z := ((tendsto_pow_const_div_const_pow_of_one_lt k big).comp
    (tendsto_add_atTop_nat 1)).const_mul a
  rw [mul_zero] at z
  obtain ⟨n,hn⟩ := (z.eventually (gt_mem_nhds zero_lt_one)).exists
  change a * (↑(n+1 : ℕ) ^ k / a ^ (n + 1)) < 1 at hn
  rw [Nat.cast_add,Nat.cast_one,pow_succ,← mul_div_assoc,mul_comm a, mul_div_mul_right _ _ ap.ne'] at hn
  have lt := (div_lt_one (pow_pos ap n)).mp hn
  have up := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n+1 by simp) hk.le
  rw [Real.rpow_natCast] at up
  exact lt.not_ge ((cap n).trans up)

theorem histogram_remove {a : ℝ} (m : ℕ) (p : ℝ)
    (cap : ∀ n : ℕ, a ^ n ≤ ((Fintype.card (Fin m → Fin (n+1)) : ℝ) ^ 2) ^ p) : a ≤ 1 := by
  apply tensor_polynomial_remove (t := (m:ℝ) * (2 * p))
  intro n
  have h : (0:ℝ) ≤ n+1 := by positivity
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Real.rpow_natCast_mul h,Real.rpow_mul (pow_nonneg h m),Real.rpow_two] using cap n

end QuantumSpectral
