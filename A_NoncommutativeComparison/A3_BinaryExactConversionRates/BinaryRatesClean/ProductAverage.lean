import WeightedCircle
import ApproxRatio

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory Filter Topology

theorem product_average {a C : ℝ} (f g : (Unit → ℂ) → ℝ)
    (i : Integrable f (directions Unit)) (j : Integrable g (directions Unit))
    (p : ∀ w, 0 ≤ f w) (q : ∀ w, 0 ≤ g w)
    (h : ∀ᵐ w ∂directions Unit, g w ≤ C)
    (l : ∀ Q : Polynomial ℂ, Q.eval 0 = 1 →
      a ≤ ∫ w : Unit → ℂ, ‖Q.eval (w ())‖ ^ 2 * (f w * g w) ∂directions Unit) :
    a ≤ (∫ w, f w ∂directions Unit) * ∫ w, g w ∂directions Unit := by
  have ig : Integrable (fun w => f w * g w) (directions Unit) :=
    i.mul_bdd j.aestronglyMeasurable (h.mono fun w hw => by
      rw [Real.norm_of_nonneg (q w)]
      exact hw)
  let F := ∫ w, f w ∂directions Unit
  let G := ∫ w, g w ∂directions Unit
  have t : Tendsto (fun ε : ℝ => (F + ε) * (G + ε)) (𝓝[>] 0) (𝓝 (F * G)) := by
    have c : Continuous (fun ε : ℝ => (F + ε) * (G + ε)) := by fun_prop
    simpa [ContinuousWithinAt] using c.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε e
  obtain ⟨r,c,u,d,_,b⟩ := approx_ratio_int f g i j p q h ε e
  have s := weighted_circle _ r ig (fun w => mul_nonneg (p w) (q w)) c u l
  have rpos : 0 ≤ ∫ w, f w * g w / r w ∂directions Unit :=
    integral_nonneg fun w => div_nonneg (mul_nonneg (p w) (q w)) (u w).le
  exact s.trans (mul_le_mul d b rpos (add_nonneg (integral_nonneg p) (le_of_lt e)))

end CircleRead

#print axioms CircleRead.product_average
