import ShiftDensity

noncomputable section
namespace SphereCalculus
open Matrix MeasureTheory Metric

theorem shift_unit_norm {w : Unit → ℂ} (u : star w ⬝ᵥ w = 1) : ‖w ()‖ = 1 := by
  have q : ‖w ()‖ ^ 2 = 1 := by
    simpa only [dotProduct, Fintype.sum_unique, Pi.star_apply, norm_mul, norm_star,
      norm_one, sq] using congrArg norm u
  nlinarith [norm_nonneg (w ())]

theorem shift_uniform {I : Type*} [Fintype I]
    (F : (Unit → ℂ) → (I → ℂ) → ℝ) (c : Continuous (Function.uncurry F))
    (g : I → (Unit → ℂ) → ℝ) (b : ∀ i, Continuous (g i))
    (h : ∀ i w, g i w ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) (e : 0 < ε) :
    ∃ n : ℕ, ∃ P : I → Polynomial ℂ, (∀ i, (P i).eval 0 = 0) ∧
      ∀ w u : Unit → ℂ, star w ⬝ᵥ w = 1 → star u ⬝ᵥ u = 1 →
        F w (fun i => (P i).eval (w ()) * u ()) ≤
          F w (fun i => (g i w : ℂ) * ((w () ^ n) * u ())) + ε := by
  have k := (isCompact_closedBall (0 : Unit → ℂ) 1).prod
    (isCompact_closedBall (0 : I → ℂ) 2)
  obtain ⟨δ, p, d⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous c.continuousOn) ε e
  let r := min 1 δ
  have v : 0 < r := lt_min one_pos p
  obtain ⟨n,P,z,t⟩ := finite_shift Finset.univ g b r v
  refine ⟨n, P, z, fun w u hw hu => ?_⟩
  let A := fun i => (P i).eval (w ()) * u ()
  let B := fun i => (g i w : ℂ) * ((w () ^ n) * u ())
  have ws : w ∈ closedBall (0 : Unit → ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    cases j
    exact (shift_unit_norm hw).le
  have nb : ‖B‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold B
    rw [norm_mul, norm_mul, norm_pow, shift_unit_norm hw, shift_unit_norm hu,
      one_pow, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h i w).1]
    exact (h i w).2
  have ab : dist A B < r := by
    apply (dist_pi_lt_iff v).mpr
    intro i
    unfold A B
    rw [dist_eq_norm, ← mul_assoc, ← sub_mul, norm_mul, shift_unit_norm hu, mul_one]
    exact t i (Finset.mem_univ i) w hw
  have bs : B ∈ closedBall (0 : I → ℂ) 2 := by
    rw [mem_closedBall, dist_zero_right]
    exact nb.trans (by norm_num)
  have as' : A ∈ closedBall (0 : I → ℂ) 2 := by
    rw [mem_closedBall, dist_zero_right]
    have a := dist_triangle A B 0
    rw [dist_zero_right, dist_zero_right] at a
    have q : r ≤ 1 := min_le_left _ _
    linarith
  have near : dist (w,A) (w,B) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using p) (ab.trans_le (min_le_right _ _))
  have est := d (w,A) ⟨ws,as'⟩ (w,B) ⟨ws,bs⟩ near
  change dist (F w A) (F w B) < ε at est
  rw [Real.dist_eq] at est
  exact le_of_lt (sub_lt_iff_lt_add'.mp (abs_lt.mp est).2)

end SphereCalculus

#print axioms SphereCalculus.shift_unit_norm
#print axioms SphereCalculus.shift_uniform
