import DiskRead
import AnalyticColumns

noncomputable section
namespace LieMemory
open Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem axis_smooth {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ y u, (S y).P u = exp (D y u))
    (t : ℝ) (x : E) :
    ContDiffAt ℝ 2 (fun y : ℝ × E => lineField S y.2 (Complex.I * y.1)) (t,x) := by
  obtain ⟨f,hf,hc⟩ := analytic_columns D hm hb hs
  let a (y : ℝ × E) := Complex.I * (y.1 : ℂ)
  let z (y : ℝ × E) := stripCoordinate (a y)
  have ha (y : ℝ × E) : |(a y).re| < 1 := by simp [a]
  have hz (y : ℝ × E) : ‖z y‖ < 1 := stripCoordinate_norm (ha y)
  have s : ContDiffAt ℝ 2 a (t,x) :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,x) contDiffAt_fst)
  have p : ContDiffAt ℝ 2 z (t,x) :=
    ((stripCoordinate_analytic (ha (t,x))).contDiffAt.restrict_scalars ℝ).comp (t,x) s
  have q : ContDiffAt ℝ 2 (fun y => diskRead d (z y)) (t,x) :=
    ((diskRead_analytic d (hz (t,x))).contDiffAt.restrict_scalars ℝ).comp (t,x) p
  let L : ((Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d) →L[ℝ]
      ((Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d) :=
    ContinuousLinearMap.restrictScalarsL ℂ (Fin d → BoundarySpace (Fiber d)) (Space d) ℝ ℝ
  have sl : ContDiff ℝ 2 L :=
    ContinuousLinearMap.contDiff
      (E := ((Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d))
      (F := ((Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d)) L
  have q' : ContDiffAt ℝ 2 (fun y => L (diskRead d (z y))) (t,x) :=
    sl.contDiffAt.comp (t,x) q
  have s' : ContDiffAt ℝ 2 (fun y : ℝ × E => f y.2) (t,x) :=
    (hf x).contDiffAt.comp (t,x) contDiffAt_snd
  have r : ContDiffAt ℝ 2 (fun y : ℝ × E => diskRead d (z y) (f y.2)) (t,x) :=
    q'.clm_apply s'
  have he : (fun y : ℝ × E => lineField S y.2 (Complex.I * y.1)) =
      (fun y : ℝ × E => (diskRead d (z y) (f y.2))ᴴ) := by
    funext y
    rw [diskRead_eq (hc y.2) (hz y)]
    have h := (S y.2).pair.reflection (a y)
    rw [show -conj (a y) = a y by simp [a]] at h
    exact h.symm
  rw [he]
  exact (starL' ℝ : Space d ≃L[ℝ] Space d).contDiff.contDiffAt.comp (t,x) r

end LieMemory
