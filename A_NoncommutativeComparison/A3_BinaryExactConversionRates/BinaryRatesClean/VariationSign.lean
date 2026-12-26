import LogCurvature

noncomputable section
namespace CircleLimits
open scoped RealInnerProductSpace

theorem variation_scalar {C C₁ C₂ V R U : ℝ} (p : 0 < C) (q : 0 ≤ V)
    (e : C₂ = C₁ ^ 2 / C + V + R - U - 2 * V) (h : R ≤ U) :
    C * C₂ ≤ C₁ ^ 2 := by
  rw [mul_comm, ← le_div_iff₀ p]
  linarith only [e, q, h]

theorem variation_sign {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p v r F : E} {C C₁ C₂ U : ℝ} (c : 0 < C) (pp : ⟪p, p⟫ = C)
    (pv : ⟪p, v⟫ = 0) (pr : ⟪p, r⟫ = 0) (vr : ⟪v, r⟫ = 0)
    (f : F = (-C₁ / C) • p + v + r)
    (e : C₂ = ⟪F, F⟫ - U - 2 * ⟪v, v⟫) (h : ⟪r, r⟫ ≤ U) :
    C * C₂ ≤ C₁ ^ 2 := by
  have vp : ⟪v, p⟫ = 0 := (real_inner_comm p v).trans pv
  have rp : ⟪r, p⟫ = 0 := (real_inner_comm p r).trans pr
  have rv : ⟪r, v⟫ = 0 := (real_inner_comm v r).trans vr
  have sq : (-C₁ / C) * ((-C₁ / C) * C) = C₁ ^ 2 / C := by
    rw [div_mul_cancel₀ _ c.ne']
    ring
  have proj : ⟪F, F⟫ = C₁ ^ 2 / C + ⟪v, v⟫ + ⟪r, r⟫ := by
    rw [f]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      pp, pv, pr, vr, vp, rp, rv, sq, mul_zero, add_zero, zero_add]
  rw [proj] at e
  exact variation_scalar c real_inner_self_nonneg e h

end CircleLimits
#print axioms CircleLimits.variation_scalar
#print axioms CircleLimits.variation_sign
