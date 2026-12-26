import QuantumCommon.Core
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Sparse nonnegative representations of finite sums. -/
namespace QuantumCommon

theorem spin_shorten {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {r R : ℕ} (v : Fin r → E) (h : Module.finrank ℝ E < R) :
    ∃ (w : Fin R → ℝ) (f : Fin R → Option (Fin r)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i • ((f i).elim 0 v)) = ∑ j, v j := by
  classical
  by_cases hr : r = 0
  · subst r
    exact ⟨fun _ => 0, fun _ => none, fun _ => le_rfl, by simp⟩
  have hn : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hh : (r : ℝ)⁻¹ • ∑ j, v j ∈ convexHull ℝ (Set.range v) := by
    have he := Finset.univ.centerMass_mem_convexHull (w := fun _ : Fin r => (1 : ℝ))
      (z := v) (s := Set.range v) (fun _ _ => zero_le_one)
      (by simpa using (Nat.cast_pos (α := ℝ)).mpr (Nat.pos_of_ne_zero hr))
      (fun i _ => Set.mem_range_self i)
    simpa [Finset.centerMass] using he
  obtain ⟨I, inst, z, a, hz, ha, hp, _, he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  have hi : Fintype.card I ≤ R :=
    ha.card_le_finrank_succ.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans h)
  let e : I ↪ Fin R := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hi)
  choose t ht using fun i => hz (Set.mem_range_self i)
  let w := Function.extend e (fun i => (r : ℝ) * a i) (fun _ => 0)
  let f := Function.extend e (fun i => some (t i)) (fun _ => none)
  have hw (j) (hj : j ∉ Set.range e) : w j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨w, f, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [show w (e i) = _ from e.injective.extend_apply _ _ i]
      exact mul_nonneg (Nat.cast_nonneg _) (hp i).le
    · rw [hw j hj]
  · calc
      _ = ∑ i, ((r : ℝ) * a i) • z i := by
        symm
        apply Fintype.sum_of_injective e e.injective
        · intro j hj
          rw [hw j hj, zero_smul]
        · intro i
          simp [w, f, e.injective.extend_apply, ht]
      _ = _ := by
        simp_rw [mul_smul]
        rw [← Finset.smul_sum, he, smul_inv_smul₀ hn]

end QuantumCommon

