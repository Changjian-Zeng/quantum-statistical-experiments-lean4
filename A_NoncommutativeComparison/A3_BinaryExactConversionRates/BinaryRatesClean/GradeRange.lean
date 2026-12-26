import RangeIteration

noncomputable section
namespace SphereMoments

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
  {q : H → ℝ} {F T : E →ₗ[ℝ] H}

theorem grade_range (V : ℕ → Submodule ℝ H) (base : V 0 ≤ F.range)
    (step : ∀ n, ∀ y ∈ V (n+1), ∃ (a : ℝ) (z : E), 0 < a ∧ a • y - F z ∈ V n)
    (n : ℕ) : V n ≤ F.range := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro y hy
    obtain ⟨a, z, ha, hz⟩ := step n y hy
    have l := F.range.add_mem (ih hz) (LinearMap.mem_range_self F z)
    rw [sub_add_cancel] at l
    simpa only [inv_smul_smul₀ ha.ne'] using F.range.smul_mem a⁻¹ l

theorem grade_approx (V : ℕ → Submodule ℝ H) (base : V 0 ≤ F.range)
    (step : ∀ n, ∀ y ∈ V (n+1), ∃ (a : ℝ) (z : E), 0 < a ∧ a • y - F z ∈ V n)
    (pert : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ v ∈ V n, q (T z - v) < ε) :
    Approximates q (F.range ⊔ T.range) F.range := by
  intro y hy ε he
  obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp ht
  obtain ⟨n, v, hv, e⟩ := pert z ε he
  refine ⟨u + v, F.range.add_mem hu (grade_range V base step n hv), ?_⟩
  rw [add_sub_add_left_eq_sub]
  exact e

end SphereMoments

#print axioms SphereMoments.grade_range
#print axioms SphereMoments.grade_approx
