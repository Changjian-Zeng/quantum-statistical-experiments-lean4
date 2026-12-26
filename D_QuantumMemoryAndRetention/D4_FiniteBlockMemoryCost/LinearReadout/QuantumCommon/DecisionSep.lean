import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! Simultaneous stochastic processing of two rows by finite convex separation. -/
namespace QuantumCommon

variable {O I : Type} [Fintype O] [Fintype I]

private def decisionReach (X Y : O → ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {z | ∃ K : I → O → ℝ, (∀ i t, 0 ≤ K i t) ∧ (∀ t, ∑ i, K i t = 1) ∧
    (∀ i, ∑ t, K i t * X t = z.1 i) ∧ (∀ i, ∑ t, K i t * Y t = z.2 i)}

private theorem decision_convex (X Y : O → ℝ) :
    Convex ℝ (decisionReach (I := I) X Y) := by
  rintro z ⟨K,hk,sk,xk,yk⟩ w ⟨L,hl,sl,xl,yl⟩ a b ha hb hab
  refine ⟨fun i t => a * K i t + b * L i t,
    fun i t => add_nonneg (mul_nonneg ha (hk i t)) (mul_nonneg hb (hl i t)), ?_, ?_, ?_⟩
  · intro t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sk, sl, mul_one,
      mul_one, hab]
  · intro i
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, xk, xl,
      Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro i
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, yk, yl,
      Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem decision_sep [Nonempty I] (X Y : O → ℝ) (P Q : I → ℝ)
    (h : ∀ a b : I → ℝ, ∑ i, (a i * P i + b i * Q i) ≤
      ∑ t, Finset.univ.sup' Finset.univ_nonempty (fun i => a i * X t + b i * Y t)) :
    ∃ K : I → O → ℝ, (∀ i t, 0 ≤ K i t) ∧ (∀ t, ∑ i, K i t = 1) ∧
      (∀ i, ∑ t, K i t * X t = P i) ∧ (∀ i, ∑ t, K i t * Y t = Q i) := by
  classical
  let e : I → (I → ℝ) × (I → ℝ) := fun i => (Pi.single i 1, 0)
  let g : I → (I → ℝ) × (I → ℝ) := fun i => (0, Pi.single i 1)
  let D : (O → I) → (I → ℝ) × (I → ℝ) :=
    fun f => ∑ t, (X t • e (f t) + Y t • g (f t))
  have hd : Set.range D ⊆ decisionReach X Y := by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun i t => if i = f t then 1 else 0, fun i t => by by_cases hi : i = f t <;> simp [hi],
      fun t => by simp, fun i => ?_, fun i => ?_⟩
    · simp [D, e, g, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [D, e, g, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  change (P,Q) ∈ decisionReach X Y
  apply convexHull_min hd (decision_convex X Y)
  by_contra hz
  have hc := ((Set.finite_range D).isCompact_convexHull ℝ).isClosed
  obtain ⟨L, r, hl, hr⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hz
  let a (i : I) := L (e i)
  let b (i : I) := L (g i)
  have he : (P,Q) = ∑ i, (P i • e i + Q i • g i) := by
    ext i <;> simp [e, g, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hs (t : O) : ∃ i, Finset.univ.sup' Finset.univ_nonempty
      (fun i => a i * X t + b i * Y t) = a i * X t + b i * Y t := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := I))
      (fun i => a i * X t + b i * Y t)
    exact ⟨i, hi⟩
  choose f hf using hs
  have hlt := (hl (D f) (subset_convexHull ℝ _ ⟨f,rfl⟩)).trans hr
  apply hlt.not_ge
  rw [he]
  simp only [D, map_sum, map_add, map_smul, smul_eq_mul]
  have hh := h a b
  simp_rw [hf] at hh
  simpa only [a, b, mul_comm] using hh

end QuantumCommon
