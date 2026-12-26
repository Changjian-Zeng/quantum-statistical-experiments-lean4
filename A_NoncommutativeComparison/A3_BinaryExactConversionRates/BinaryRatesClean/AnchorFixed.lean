import AnchorFixedBound

noncomputable section

open Set

namespace AnchorRates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem anchor_eigen {K : Set E} (nk : K.Nonempty) (ck : IsCompact K)
    (vk : Convex ℝ K) (A : E →ₗ[ℝ] E) (u : E →ₗ[ℝ] ℝ)
    (ca : Continuous A) (cu : Continuous u)
    (onK : ∀ x ∈ K, u x = 1) (pos : ∀ x ∈ K, 0 < u (A x))
    (stay : ∀ x ∈ K, (u (A x))⁻¹ • A x ∈ K) :
    ∃ x ∈ K, A x = u (A x) • x := by
  let R : Set ℝ := {t | ∃ x ∈ K, t • x - A x ∈ baseHull K}
  have rc : IsClosed R := by
    unfold R
    apply anchor_projection ck
    exact (baseHull_closed ck cu onK).preimage
      (show Continuous (fun p : ℝ × E => p.1 • p.2 - A p.2) by fun_prop)
  have rn : R.Nonempty := by
    obtain ⟨b, hb, x, hx, r, hr, eq⟩ := anchor_bound nk ck vk A u ca cu onK pos stay
    exact ⟨u (A b), x, hx, r, hr, b, hb, eq⟩
  have rb : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, hv⟩
    have le := (baseHull_normal onK hv).1
    rw [map_sub, map_smul, onK x hx, smul_eq_mul, mul_one] at le
    exact (pos x hx).le.trans (sub_nonneg.mp le)
  let t := sInf R
  have low : IsLeast R t := rc.isLeast_csInf rn rb
  let H : Set E := K ∩ {x | t • x - A x ∈ baseHull K}
  have nh : H.Nonempty := by
    obtain ⟨x, hx, hv⟩ := low.1
    exact ⟨x, hx, hv⟩
  have ch : IsCompact H :=
    ck.inter_right ((baseHull_closed ck cu onK).preimage
      (show Continuous (fun x : E => t • x - A x) by fun_prop))
  have vh : Convex ℝ H := by
    intro x hx y hy a b ha hb sum
    refine ⟨vk hx.1 hy.1 ha hb sum, ?_⟩
    change t • (a • x + b • y) - A (a • x + b • y) ∈ baseHull K
    rw [show t • (a • x + b • y) - A (a • x + b • y) =
        a • (t • x - A x) + b • (t • y - A y) by
          rw [map_add, map_smul, map_smul]
          module]
    exact baseHull_add vk (baseHull_smul hx.2 ha) (baseHull_smul hy.2 hb)
  have sh (x : E) (hx : x ∈ H) : (u (A x))⁻¹ • A x ∈ H := by
    refine ⟨stay _ hx.1, ?_⟩
    have h := baseHull_smul (baseHull_stable stay pos hx.2) (inv_nonneg.mpr (pos _ hx.1).le)
    change t • ((u (A x))⁻¹ • A x) - A ((u (A x))⁻¹ • A x) ∈ baseHull K
    rw [map_smul, smul_comm t, ← smul_sub]
    rw [map_sub, map_smul] at h
    exact h
  obtain ⟨b, hb, x, hx, r, hr, eq⟩ :=
    anchor_bound nh ch vh A u ca cu (fun z hz => onK z hz.1) (fun z hz => pos z hz.1) sh
  have le : t ≤ u (A b) := low.2 ⟨x, hx.1, r, hr, b, hb.1, eq⟩
  obtain ⟨nn, y, _, hy⟩ := baseHull_normal onK hb.2
  rw [map_sub, map_smul, onK _ hb.1, smul_eq_mul, mul_one] at nn hy
  have he : t = u (A b) := le.antisymm (sub_nonneg.mp nn)
  rw [he, sub_self, zero_smul, sub_eq_zero] at hy
  exact ⟨b, hb.1, hy.symm⟩

theorem anchor_fixed {K : Set E} (nk : K.Nonempty) (ck : IsCompact K)
    (vk : Convex ℝ K) (T : E →ₗ[ℝ] E) (u : E →ₗ[ℝ] ℝ)
    (ct : Continuous T) (cu : Continuous u)
    (onK : ∀ x ∈ K, u x = 1) (nn : ∀ x ∈ K, 0 ≤ u (T x))
    (stay : ∀ x ∈ K, (1 + u (T x))⁻¹ • (x + T x) ∈ K) :
    ∃ x ∈ K, T x = u (T x) • x := by
  let A : E →ₗ[ℝ] E := LinearMap.id + T
  have ca : Continuous A := continuous_id.add ct
  have eq (x : E) (hx : x ∈ K) : u (A x) = 1 + u (T x) := by
    change u (x + T x) = _
    rw [map_add, onK _ hx]
  have pos (x : E) (hx : x ∈ K) : 0 < u (A x) := by
    rw [eq _ hx]
    exact add_pos_of_pos_of_nonneg one_pos (nn _ hx)
  have step (x : E) (hx : x ∈ K) : (u (A x))⁻¹ • A x ∈ K := by
    rw [eq _ hx]
    exact stay _ hx
  obtain ⟨x, hx, he⟩ := anchor_eigen nk ck vk A u ca cu onK pos step
  rw [eq _ hx, add_smul, one_smul] at he
  exact ⟨x, hx, add_left_cancel (show x + T x = x + u (T x) • x from he)⟩

end AnchorRates

#print axioms AnchorRates.anchor_eigen
#print axioms AnchorRates.anchor_fixed

