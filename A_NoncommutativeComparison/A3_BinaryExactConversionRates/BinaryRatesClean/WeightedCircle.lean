import ReadMatrix

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments CircleLimits MeasureTheory Filter Topology Real

theorem circle_bdd_mul {f g : (Unit → ℂ) → ℝ} (i : Integrable f (directions Unit))
    (c : Continuous g) : Integrable (fun w => g w * f w) (directions Unit) := by
  obtain ⟨K,h⟩ := unit_bound (F := g) fun _ _ => c.continuousAt
  exact i.bdd_mul c.aestronglyMeasurable ((directions_unit Unit).mono h)

theorem circle_exp_mean {g : (Unit → ℂ) → ℝ} (c : Continuous g) :
    exp (∫ w, g w ∂directions Unit) ≤ ∫ w, exp (g w) ∂directions Unit := by
  let _ := directions_prob Unit
  have i : Integrable g (directions Unit) := shell_int fun _ _ => c.continuousAt
  have j : Integrable (exp ∘ g) (directions Unit) := shell_int fun _ _ => c.rexp.continuousAt
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) i j

theorem weighted_circle {a : ℝ} (f g : (Unit → ℂ) → ℝ)
    (i : Integrable f (directions Unit)) (p : ∀ w, 0 ≤ f w)
    (b : Continuous g) (h : ∀ w, 0 < g w)
    (l : ∀ Q : Polynomial ℂ, Q.eval 0 = 1 →
      a ≤ ∫ w : Unit → ℂ, ‖Q.eval (w ())‖ ^ 2 * f w ∂directions Unit) :
    a ≤ (∫ w, g w ∂directions Unit) * ∫ w, f w / g w ∂directions Unit := by
  let m := ∫ w, log (g w) ∂directions Unit
  let C := ∫ w, f w / g w ∂directions Unit
  let K := ∫ w, f w ∂directions Unit
  have c : Continuous (fun w => log (g w)) := b.log fun w => (h w).ne'
  have j : Integrable (fun w => f w / g w) (directions Unit) := by
    simp_rw [div_eq_inv_mul]
    exact circle_bdd_mul i (b.inv₀ fun w => (h w).ne')
  have hc : 0 ≤ C := integral_nonneg fun w => div_nonneg (p w) (h w).le
  have d : exp m ≤ ∫ w, g w ∂directions Unit := by
    simpa only [exp_log (h _)] using circle_exp_mean c
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d hc)
  have t : Tendsto (fun r : ℝ => exp (m + r) * C + r * K) (𝓝[>] 0) (𝓝 (exp m * C)) := by
    have s : Continuous (fun r : ℝ => exp (m + r) * C + r * K) := by fun_prop
    simpa [ContinuousWithinAt] using s.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨P,p₀,u⟩ := analytic_ceiling _ c r hr
  obtain ⟨Q,q₀,v⟩ := circle_series P p₀ r hr
  have cq : Continuous (fun w : Unit → ℂ => ‖Q.eval (w ())‖ ^ 2) :=
    (Q.continuous.comp (continuous_apply ())).norm.pow 2
  have eq : exp (m + r) * C + r * K =
      ∫ w, exp (m + r) * (f w / g w) + r * f w ∂directions Unit := by
    rw [integral_add (j.const_mul _) (i.const_mul _), integral_const_mul, integral_const_mul]
  rw [eq]
  refine (l Q q₀).trans (integral_mono_ae (circle_bdd_mul i cq)
    ((j.const_mul _).add (i.const_mul _)) ?_)
  filter_upwards [directions_unit Unit] with w hw
  have o : exp (2 * (P.eval (w ())).re) ≤ exp (m + r) / g w := by
    rw [le_div_iff₀ (h w)]
    simpa only [exp_add, exp_log (h w)] using exp_le_exp.mpr (u w hw)
  have t' : ‖Q.eval (w ())‖ ^ 2 ≤ exp (m + r) / g w + r := by
    linarith only [(abs_lt.mp (v w hw)).2, o]
  refine (mul_le_mul_of_nonneg_right t' (p w)).trans_eq ?_
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]

end CircleRead

#print axioms CircleRead.circle_bdd_mul
#print axioms CircleRead.circle_exp_mean
#print axioms CircleRead.weighted_circle
