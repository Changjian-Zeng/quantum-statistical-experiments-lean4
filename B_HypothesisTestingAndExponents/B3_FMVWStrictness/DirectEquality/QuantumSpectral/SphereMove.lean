import QuantumSpectral.OrbitFlat
import QuantumSpectral.StrongDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Isometries of the matrix sphere and inner products of tensor powers. -/
noncomputable section

namespace QuantumSpectral
open Matrix ZeroInterDuality

private theorem move_vector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ U : E →ₗᵢ[ℂ] E, U x = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (h.symm.trans (by rw [hx, norm_zero]))
    exact ⟨LinearIsometry.id, hx.trans hy.symm⟩
  let S := Submodule.span ℂ ({x} : Set E)
  let L : S →ₗᵢ[ℂ] E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℂ E y).comp (LinearEquiv.coord ℂ E x hx).toLinearMap
      norm_map' := by
        intro z
        change ‖LinearEquiv.coord ℂ E x hx z • y‖ = ‖z.val‖
        rw [norm_smul, ← h, ← norm_smul, LinearEquiv.coord_apply_smul] }
  let u : S := ⟨x, Submodule.mem_span_singleton_self x⟩
  refine ⟨L.extend, (L.extend_apply u).trans ?_⟩
  change LinearEquiv.coord ℂ E x hx u • y = y
  rw [LinearEquiv.coord_self, one_smul]

variable {m : ℕ}

/-- Two matrices of equal Frobenius norm are related by an isometry
preserving the full complex inner product. -/
theorem sphere_move {X Y : Space m} (h : sq X = sq Y) :
    ∃ U : Space m → Space m, U X = Y ∧
      ∀ A B : Space m, ((U A)ᴴ * U B).trace = (Aᴴ * B).trace := by
  let E := EuclideanSpace ℂ (Fin m × Fin m)
  let v (A : Space m) : E := WithLp.toLp 2 (flat A)
  let w (a : E) := unflat a.ofLp
  have ip (A B : Space m) : inner ℂ (v A) (v B) = (Aᴴ * B).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact flat_dot A B
  have hs (A : Space m) : ‖v A‖ ^ 2 = sq A := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ip]
    rfl
  obtain ⟨L, e⟩ := move_vector (E := E) (x := v X) (y := v Y)
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hs X).trans (h.trans (hs Y).symm)))
  refine ⟨fun A => w (L (v A)), congrArg w e, fun A B => ?_⟩
  rw [← ip, ← ip]
  exact L.inner_map_map _ _

theorem sphere_word (X Y : Space m) (n : ℕ) :
    ((matTensorPow X n)ᴴ * matTensorPow Y n).trace = (Xᴴ * Y).trace ^ n := by
  rw [word_adj, ← word_mul, matTensorPow_trace]

end QuantumSpectral
