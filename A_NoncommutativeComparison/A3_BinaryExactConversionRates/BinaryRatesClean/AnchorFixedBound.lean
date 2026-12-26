import AnchorFixedCone

noncomputable section

open Set

namespace AnchorRates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem anchor_bound {K : Set E} (nk : K.Nonempty) (ck : IsCompact K)
    (vk : Convex ℝ K) (A : E →ₗ[ℝ] E) (u : E →ₗ[ℝ] ℝ)
    (ca : Continuous A) (cu : Continuous u)
    (onK : ∀ x ∈ K, u x = 1) (pos : ∀ x ∈ K, 0 < u (A x))
    (stay : ∀ x ∈ K, (u (A x))⁻¹ • A x ∈ K) :
    ∃ b ∈ K, ∃ x ∈ K, ∃ r : ℝ, 0 ≤ r ∧ u (A b) • x - A x = r • b := by
  obtain ⟨b, hb, hmax⟩ := ck.exists_isMaxOn nk (cu.comp ca).continuousOn
  let M := u (A b)
  have pm : 0 < M := pos b hb
  have up (x : E) (hx : x ∈ K) : u (A x) ≤ M := hmax hx
  let F : E →ₗ[ℝ] E := M⁻¹ • (A + (M • u - u.comp A).smulRight b)
  have cf : Continuous F := by
    change Continuous (fun x => M⁻¹ • (A x + (M * u x - u (A x)) • b))
    fun_prop
  have ff (x : E) (hx : x ∈ K) : F x = M⁻¹ • (A x + (M - u (A x)) • b) := by
    change M⁻¹ • (A x + (M * u x - u (A x)) • b) = _
    rw [onK _ hx, mul_one]
  have stable (x : E) (hx : x ∈ K) : F x ∈ K := by
    have px := pos _ hx
    have sum : M⁻¹ * u (A x) + M⁻¹ * (M - u (A x)) = 1 := by
      rw [← mul_add, show u (A x) + (M - u (A x)) = M by ring, inv_mul_cancel₀ pm.ne']
    have step := vk (stay _ hx) hb (mul_nonneg (inv_nonneg.mpr pm.le) px.le)
      (mul_nonneg (inv_nonneg.mpr pm.le) (sub_nonneg.mpr (up _ hx))) sum
    rw [mul_smul, smul_inv_smul₀ px.ne', mul_smul, ← smul_add] at step
    rw [ff _ hx]
    exact step
  obtain ⟨x, hx, fx⟩ := anchor_average nk ck vk F cf stable
  refine ⟨b, hb, x, hx, M - u (A x), sub_nonneg.mpr (up _ hx), ?_⟩
  have h := congrArg (fun v : E => M • v) (fx.symm.trans (ff x hx))
  change M • x = M • M⁻¹ • (A x + (M - u (A x)) • b) at h
  rw [smul_inv_smul₀ pm.ne'] at h
  change M • x - A x = _
  rw [h, add_sub_cancel_left]

end AnchorRates

#print axioms AnchorRates.anchor_bound

