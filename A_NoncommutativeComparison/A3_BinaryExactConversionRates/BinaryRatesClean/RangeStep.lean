import RangeIteration

noncomputable section
namespace SphereMoments

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    {q : H → ℝ} {U : Submodule ℝ H} {F T : E →ₗ[ℝ] H} {C t s : ℝ}

theorem range_step (nn : ∀ f, 0 ≤ q f) (sub : ∀ f g, q (f-g) ≤ 2*q f + 2*q g)
    (sc : ∀ r : ℝ, ∀ f, q (r • f) = r^2 * q f)
    (inc : ∀ r : ℝ, (F + r • T).range ≤ U)
    (c : 0 ≤ C) (d : (s - t)^2 * C ≤ 1/32)
    (est : ∀ z, q (T z) ≤ C * q ((F + t • T) z))
    (a : Approximates q U (F + t • T).range) :
    Approximates q U (F + s • T).range := by
  apply approximation_iterate (inc s)
  intro y hy
  rcases (nn y).eq_or_lt with e | p
  · exact ⟨0, Submodule.zero_mem _, by simp [← e]⟩
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := a y hy (q y / 16) (by positivity)
  let v := (F + t • T) z
  have g : q v ≤ 2 * q y + 2 * q (y - v) := by
    simpa only [sub_sub_cancel] using sub y (y - v)
  refine ⟨(F + s • T) z, ⟨z, rfl⟩, half_step c d p (nn _) h g ?_⟩
  have e : y - (F + s • T) z = (y - v) - (s - t) • T z := by
    simp only [v, LinearMap.add_apply, LinearMap.smul_apply, sub_smul]
    abel
  rw [e]
  refine (sub _ _).trans ?_
  rw [sc, ← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (est z) (by positivity)) _

end SphereMoments

#print axioms SphereMoments.range_step
