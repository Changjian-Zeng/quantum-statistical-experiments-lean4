import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d} {z : ℂ}

theorem StripPair.jump_ae (h : StripPair W G H a b) :
    ∀ᵐ t ∂circleLaw, G t - (H t)ᴴ = (W t - 1) * (H t)ᴴ := by
  filter_upwards [h.boundary] with t ht
  rw [sub_mul, Matrix.one_mul, ← ht.2.2, Matrix.mul_assoc, ← conjTranspose_mul,
    ht.2.1, conjTranspose_one, Matrix.mul_one]

theorem StripPair.jump_integrable (h : StripPair W G H a b) :
    Integrable (fun t => G t - (H t)ᴴ) circleLaw := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have ht : Integrable (fun t => fun i j => G t i j - conj (H t j i)) circleLaw := by
    refine integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j => ?_
    have hg : Integrable (fun t => G t i j) circleLaw := h.transposed.forward.1 j i
    have hh : Integrable (fun t => H t j i) circleLaw := h.transposed.backward.1 i j
    exact hg.sub (Complex.conjCLE.toContinuousLinearMap.integrable_comp hh)
  exact M.integrable_comp ht

theorem StripPair.jump_kernel_integrable (h : StripPair W G H a b) (hz : ‖z‖ < 1) :
    Integrable (fun t => (1 - fourier (-1) t * z)⁻¹ • (G t - (H t)ᴴ)) circleLaw := by
  let g : C(BoundaryCircle, ℂ) :=
    ⟨fun t => (1 - fourier (-1) t * z)⁻¹,
      (continuous_const.sub ((fourier (-1)).continuous.mul continuous_const)).inv₀
        (disk_factor_ne hz (-1))⟩
  exact h.jump_integrable.bdd_smul (φ := g) ‖g‖ g.continuous.aestronglyMeasurable
    (ae_of_all _ g.norm_coe_le_norm)

theorem StripPair.jump_adjoint (h : StripPair W G H a b) (hz : ‖z‖ < 1) (i j : Fin d) :
    (∫ t, (1 - fourier (-1) t * z)⁻¹ * conj (H t j i) ∂circleLaw) = (1 : Space d) i j := by
  have hh : Integrable (fun t => H t j i) circleLaw := h.transposed.backward.1 i j
  have hm : (∫ t, H t j i ∂circleLaw) = (1 : Space d) j i := by
    have h₀ := h.origin.2
    rw [stripMatrix,stripCoordinate_zero] at h₀
    simpa only [diskMatrix,Matrix.of_apply,diskSeries_zero] using
      congrArg (fun M : Space d => M j i) h₀
  have hc : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
  have he : (∫ t, (1 - fourier 1 t * conj z)⁻¹ * H t j i ∂circleLaw) = (1 : Space d) j i := by
    rw [disk_cauchy_integral hh hc]
    simp only [mul_one]
    rw [tsum_eq_single 0]
    · simp only [Nat.cast_zero, fourier_zero, one_mul, pow_zero, mul_one, hm]
    · intro n hn
      have hn' : (∫ t, fourier (n : ℤ) t * H t j i ∂circleLaw) = 0 :=
        h.transposed.backward.2 i j _ (by exact_mod_cast Nat.pos_of_ne_zero hn)
      rw [hn', zero_mul]
  have he' := congrArg (starRingEnd ℂ) he
  rw [← integral_conj] at he'
  simpa only [map_mul, map_inv₀, map_sub, map_one, starRingEnd_self_apply, fourier_neg,
    Matrix.one_apply, apply_ite (starRingEnd ℂ), map_zero, eq_comm] using he'

theorem StripPair.jump_formula (h : StripPair W G H a b) (hz : ‖z‖ < 1) :
    diskMatrix G z = 1 + ∫ t, (1 - fourier (-1) t * z)⁻¹ • (G t - (H t)ᴴ) ∂circleLaw := by
  apply Matrix.ext
  intro i j
  let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hg : Integrable (fun t => G t i j) circleLaw := h.transposed.forward.1 j i
  have hh : Integrable (fun t => conj (H t j i)) circleLaw :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (h.transposed.backward.1 i j)
  rw [Matrix.add_apply]
  change diskSeries (fun t => G t i j) z = (1 : Space d) i j +
    e (∫ t, (1 - fourier (-1) t * z)⁻¹ • (G t - (H t)ᴴ) ∂circleLaw)
  rw [← e.integral_comp_comm (h.jump_kernel_integrable hz)]
  change diskSeries (fun t => G t i j) z = (1 : Space d) i j +
    ∫ t, (1 - fourier (-1) t * z)⁻¹ * (G t i j - conj (H t j i)) ∂circleLaw
  simp_rw [mul_sub]
  rw [integral_sub (disk_cauchy_integrable hg hz (-1)) (disk_cauchy_integrable hh hz (-1)),
    h.jump_adjoint hz, diskSeries_cauchy hg hz]
  ring

end LieMemory
