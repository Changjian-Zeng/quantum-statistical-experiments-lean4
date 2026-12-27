import WeightedModes
import CompleteReturn
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter Matrix
open scoped InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator

abbrev Fiber (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d : ℕ} {a b : ℝ}

def onFiber (P : Space d) : Fiber d →L[ℂ] Fiber d :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) P

theorem fiber_inner (P : Space d) (v w : Fiber d) :
    ⟪v,onFiber P w⟫_ℂ = star (WithLp.ofLp v) ⬝ᵥ (P *ᵥ WithLp.ofLp w) :=
  dotProduct_comm _ _

theorem fiber_hermitian {P : Space d} (hp : P.IsHermitian) (v w : Fiber d) :
    ⟪onFiber P v,w⟫_ℂ = ⟪v,onFiber P w⟫_ℂ := by
  rw [fiber_inner,dotProduct_mulVec]
  change WithLp.ofLp w ⬝ᵥ star (P *ᵥ WithLp.ofLp v) = _
  rw [dotProduct_comm,star_mulVec,hp.eq]

theorem fiber_lower {P : Space d} (hl : a • (1 : Space d) ≤ P) (v : Fiber d) :
    a * ‖v‖^2 ≤ (⟪v,onFiber P v⟫_ℂ).re := by
  have h := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl)).re_dotProduct_nonneg (WithLp.ofLp v)
  rw [← fiber_inner] at h
  have he : onFiber (P - a • (1 : Space d)) v = onFiber P v - a • v := by
    apply WithLp.ofLp_injective
    change (P - a • (1 : Space d)) *ᵥ WithLp.ofLp v = P *ᵥ WithLp.ofLp v - a • WithLp.ofLp v
    rw [sub_mulVec,smul_mulVec,one_mulVec]
  rw [he,inner_sub_right,← Complex.coe_smul,inner_smul_right] at h
  change 0 ≤ (⟪v,onFiber P v⟫_ℂ - (a:ℂ) * ⟪v,v⟫_ℂ).re at h
  rw [Complex.sub_re,Complex.re_ofReal_mul] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact sub_nonneg.mp h

theorem fiber_pos {P : Space d} (ha : 0 < a) (hl : a • (1 : Space d) ≤ P) : P.PosDef := by
  have hp : 0 ≤ a • (1 : Space d) := smul_nonneg ha.le zero_le_one
  have ps := nonneg_iff_posSemidef.mp (hp.trans hl)
  refine PosDef.of_dotProduct_mulVec_pos ps.isHermitian ?_
  intro x hx
  let v : Fiber d := WithLp.toLp 2 x
  have nv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  have h := fiber_lower hl v
  rw [fiber_inner] at h
  exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le (mul_pos ha (pow_pos (norm_pos_iff.mpr nv) _)) h,
    (Complex.nonneg_iff.mp (ps.dotProduct_mulVec_nonneg x)).2⟩

structure CircleWeight (W : BoundaryCircle → Space d) (a b : ℝ) : Prop where
  measurable : AEStronglyMeasurable W circleLaw
  positive : 0 < a
  lower : ∀ᵐ t ∂circleLaw, a • (1 : Space d) ≤ W t
  upper : ∀ᵐ t ∂circleLaw, W t ≤ b • (1 : Space d)

variable {W : BoundaryCircle → Space d}

theorem CircleWeight.pos (h : CircleWeight W a b) : ∀ᵐ t ∂circleLaw, (W t).PosDef :=
  h.lower.mono fun _ ht => fiber_pos h.positive ht

theorem CircleWeight.lift (h : CircleWeight W a b) :
    ∃ A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d),
      (∀ f, ∀ᵐ t ∂circleLaw, A f t = onFiber (W t) (f t)) ∧
      (∀ f g, ⟪A f,g⟫_ℂ = ⟪f,A g⟫_ℂ) ∧
      (∀ f, a * ‖f‖^2 ≤ (⟪f,A f⟫_ℂ).re) := by
  let L : Space d →ₗ[ℂ] (Fiber d →L[ℂ] Fiber d) :=
    { toFun := onFiber
      map_add' := map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) }
  have hc : Continuous (onFiber (d := d)) := L.continuous_of_finiteDimensional
  have hf : ∀ᵐ t ∂circleLaw, ∀ v, ‖onFiber (W t) v‖ ≤ ‖b • (1 : Space d)‖ * ‖v‖ := by
    filter_upwards [h.pos,h.upper] with t hp hu
    intro v
    have hle : ‖W t‖ ≤ ‖b • (1 : Space d)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hu hp.posSemidef.nonneg
    exact ((onFiber (W t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      hle (norm_nonneg _))
  obtain ⟨A,hh⟩ := lift_field (W := fun t => onFiber (W t))
    (hc.comp_aestronglyMeasurable h.measurable) hf
  exact ⟨A,hh,field_symmetric hh (h.pos.mono fun _ ht => fiber_hermitian ht.isHermitian),
    field_lower hh (h.lower.mono fun _ ht => fiber_lower ht)⟩

end LieMemory
