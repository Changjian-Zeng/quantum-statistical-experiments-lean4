import QuantumSpectral.Moment

/-! Scaling identities and a moment upper bound on the overlap.
The atom vanishes off the common support, including at both endpoints. -/
namespace QuantumSpectral

variable {I : Type} [Fintype I] (x y : I → ℝ)

private theorem step_scale (u : ℝ) (n : ℕ) :
    scale u (n+1) = scale u n * Real.exp u := by
  simp [scale, add_mul, Real.exp_add]

theorem mass_scaled (u v : ℝ) (n : ℕ) :
    curve x y u v n =
      mass (fun i => Real.exp u * x i) (fun i => Real.exp v * y i) n 1 1 := by
  have aux (a b : ℝ) :
      mass (fun i => Real.exp u * x i) (fun i => Real.exp v * y i) n a b =
      mass x y n (scale u n * a) (scale v n * b) := by
    induction n generalizing a b with
    | zero => simp [mass, scale]
    | succ n ih =>
      rw [mass, mass]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih, step_scale, step_scale]
      congr 1 <;> ring
  simpa only [curve, mul_one] using (aux 1 1).symm

private theorem atom_lower {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) :
    min a b ≤ atomValue t a b := by
  unfold atomValue
  split
  · rename_i h
    have p := lt_min h.1 h.2
    have hlog : Real.log (min a b) ≤ t * Real.log a + (1-t) * Real.log b := by
      calc
        _ = t * Real.log (min a b) + (1-t) * Real.log (min a b) := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (Real.log_le_log p (min_le_left _ _)) ht.1)
          (mul_le_mul_of_nonneg_left (Real.log_le_log p (min_le_right _ _)) (sub_nonneg.mpr ht.2))
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log p] at h
  · rename_i h
    exact le_of_not_gt (fun p => h (lt_min_iff.mp p))

private theorem atom_product (t : ℝ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    atomValue t (a*c) (b*d) = atomValue t a b * atomValue t c d := by
  rcases ha.eq_or_lt with e | pa
  · subst a; simp [atomValue]
  rcases hb.eq_or_lt with e | pb
  · subst b; simp [atomValue]
  rcases hc.eq_or_lt with e | pc
  · subst c; simp [atomValue]
  rcases hd.eq_or_lt with e | pd
  · subst d; simp [atomValue]
  simp only [atomValue, pa, pb, pc, pd, mul_pos pa pc, mul_pos pb pd, and_self,
    ↓reduceIte, Real.log_mul pa.ne' pc.ne', Real.log_mul pb.ne' pd.ne', ← Real.exp_add]
  congr 1
  ring

theorem moment_bound (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : mass x y n 1 1 ≤ moment x y t ^ n := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      mass x y n a b ≤ atomValue t a b * moment x y t ^ n := by
    induction n generalizing a b with
    | zero => simpa only [mass, pow_zero, mul_one] using atom_lower ht a b
    | succ n ih =>
      rw [mass, pow_succ', ← mul_assoc]
      have eq : atomValue t a b * moment x y t =
          ∑ i, atomValue t a b * atomValue t (x i) (y i) := by rw [moment, Finset.mul_sum]
      rw [eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← atom_product t ha hb (hx i) (hy i)]
      exact ih _ _ (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  simpa [atomValue] using aux 1 1 zero_le_one zero_le_one

theorem moment_scaled (u v t : ℝ) :
    moment (fun i => Real.exp u * x i) (fun i => Real.exp v * y i) t =
      Real.exp (t*u+(1-t)*v) * moment x y t := by
  rw [moment, moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atomValue, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  split
  · rename_i h
    rw [Real.log_mul (Real.exp_pos u).ne' h.1.ne', Real.log_mul (Real.exp_pos v).ne' h.2.ne',
      Real.log_exp, Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  · rw [mul_zero]

end QuantumSpectral
