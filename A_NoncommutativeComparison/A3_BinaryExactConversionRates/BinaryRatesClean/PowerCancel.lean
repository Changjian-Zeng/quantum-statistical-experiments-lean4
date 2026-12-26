import ReadMatrix

noncomputable section
namespace CircleRead
open MeasureTheory SphereCalculus SphereMoments

theorem power_rotation {c : ℂ} (e : ‖c‖ = 1) :
    MeasurePreserving (fun w : Unit → ℂ => c • w) (directions Unit) (directions Unit) := by
  let _ := directions_prob Unit
  have h : Continuous (fun w : Unit → ℂ => c • w) := by fun_prop
  refine ⟨h.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact phase_real e f.continuous

theorem power_weight_int (f : (Unit → ℂ) → ℝ) (n : ℕ)
    (i : Integrable (fun w : Unit → ℂ => f (w ^ n)) (directions Unit)) (j : ℕ) :
    Integrable (fun w : Unit → ℂ => w () ^ j * (f (w ^ n) : ℂ)) (directions Unit) := by
  apply (i.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) ((continuous_apply ()).pow j).aestronglyMeasurable
  filter_upwards [directions_unit Unit] with w hw
  change ‖w () ^ j‖ ≤ 1
  rw [norm_pow, shift_unit_norm hw, one_pow]

theorem power_cancel (f : (Unit → ℂ) → ℝ) (n : ℕ) (p : 0 < n)
    (i : Integrable (fun w : Unit → ℂ => f (w ^ n)) (directions Unit))
    (j : ℕ) (a : 0 < j) (b : j < n) :
    (∫ w : Unit → ℂ, w () ^ j * (f (w ^ n) : ℂ) ∂directions Unit) = 0 := by
  let c := Complex.exp (2 * Real.pi * Complex.I / n)
  have root : IsPrimitiveRoot c n := Complex.isPrimitiveRoot_exp n p.ne'
  have rot := power_rotation (Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one p.ne')
  let F (w : Unit → ℂ) := w () ^ j * (f (w ^ n) : ℂ)
  have fixed (w : Unit → ℂ) : (c • w) ^ n = w ^ n := by
    funext l
    rw [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, root.pow_eq_one, one_mul, Pi.pow_apply]
  have move (w) : F (c • w) = c ^ j * F w := by
    unfold F
    rw [fixed, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
  have q : (∫ w, F (c • w) ∂directions Unit) = ∫ w, F w ∂directions Unit := by
    have m : AEStronglyMeasurable F ((directions Unit).map (fun w => c • w)) := by
      rw [rot.map_eq]
      exact (power_weight_int f n i j).aestronglyMeasurable
    rw [← integral_map rot.measurable.aemeasurable m, rot.map_eq]
  simp_rw [move, integral_const_mul] at q
  apply mul_left_cancel₀ (sub_ne_zero.mpr (root.pow_ne_one_of_pos_of_lt a.ne' b))
  change (c ^ j - 1) * (∫ w, F w ∂directions Unit) = _
  rw [sub_mul, q, one_mul, sub_self, mul_zero]

theorem power_poly (P : Polynomial ℂ) (f : (Unit → ℂ) → ℝ) (n : ℕ)
    (p : P.natDegree < n) (i : Integrable (fun w : Unit → ℂ => f (w ^ n)) (directions Unit)) :
    (∫ w : Unit → ℂ, (P.eval (w ())).re * f (w ^ n) ∂directions Unit) =
      (P.eval 0).re * ∫ w : Unit → ℂ, f (w ^ n) ∂directions Unit := by
  let F (j : ℕ) (w : Unit → ℂ) := P.coeff j * (w () ^ j * (f (w ^ n) : ℂ))
  have h (j) : Integrable (F j) (directions Unit) :=
    (power_weight_int f n i j).const_mul (P.coeff j)
  have z : 0 < n := (Nat.zero_le _).trans_lt p
  have ev (w : Unit → ℂ) : (P.eval (w ())).re * f (w ^ n) =
      ∑ j ∈ Finset.range n, (F j w).re := by
    rw [Polynomial.eval_eq_sum_range' p, ← Complex.re_mul_ofReal, Finset.sum_mul, Complex.re_sum]
    simp only [mul_assoc, F]
  have step (j) : (∫ w, (F j w).re ∂directions Unit) =
      (P.coeff j * ∫ w : Unit → ℂ, w () ^ j * (f (w ^ n) : ℂ) ∂directions Unit).re := by
    refine (integral_re (h j)).trans ?_
    unfold F
    rw [integral_const_mul]
    rfl
  simp_rw [ev]
  rw [integral_finsetSum (f := fun j w => (F j w).re) _ (fun j _ => (h j).re),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr z)]
  · rw [step, Polynomial.coeff_zero_eq_eval_zero]
    simp only [pow_zero, one_mul, integral_complex_ofReal, Complex.re_mul_ofReal]
  · intro j hj ne
    rw [step, power_cancel f n z i j (Nat.pos_of_ne_zero ne) (Finset.mem_range.mp hj),
      mul_zero, Complex.zero_re]

end CircleRead

#print axioms CircleRead.power_rotation
#print axioms CircleRead.power_weight_int
#print axioms CircleRead.power_cancel
#print axioms CircleRead.power_poly
