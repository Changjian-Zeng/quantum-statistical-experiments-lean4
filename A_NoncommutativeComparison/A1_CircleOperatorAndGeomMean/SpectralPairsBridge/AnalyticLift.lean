import SmallGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
noncomputable section
namespace SpectralPairs
open Filter Topology

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
theorem partial_injective {f : E × B → E × B} {b : B}
    (hf : AnalyticAt ℝ f (0,b)) (he : ∀ z, (f z).1 = z.1)
    (hb : ∀ v, f (0,v) = (0,v)) : Function.Injective (fderiv ℝ f (0,b)) := by
  let A := ContinuousLinearMap.fst ℝ E B
  let i := ContinuousLinearMap.inr ℝ E B
  have d := hf.differentiableAt.hasFDerivAt
  have hd := (A.hasFDerivAt.comp (0,b) d)
  rw [show A ∘ f = A from funext he] at hd
  have hi : HasFDerivAt f (fderiv ℝ f (0,b)) (i b) := d
  have h := hi.comp b i.hasFDerivAt
  rw [show f ∘ i = i from funext hb] at h
  intro x y e
  have a : x.1 = y.1 := by
    have eq := hd.unique A.hasFDerivAt
    change A x = A y
    exact (congrArg (fun u : E × B →L[ℝ] E => u x) eq).symm.trans
      ((congrArg A e).trans (congrArg (fun u : E × B →L[ℝ] E => u y) eq))
  have eq := h.unique i.hasFDerivAt
  have diff : x-y = i (x.2-y.2) := by ext <;> simp [i,a]
  apply sub_eq_zero.mp
  have r := congrArg (fun u : B →L[ℝ] E × B => u (x.2-y.2)) eq
  change fderiv ℝ f (0,b) (i (x.2-y.2)) = i (x.2-y.2) at r
  rw [← diff,map_sub,e,sub_self] at r
  exact r.symm

theorem cluster_inverse_lift {f : E × B → E × B} {b : B}
    (hf : AnalyticAt ℝ f (0,b)) (he : ∀ z, (f z).1 = z.1)
    (hb : ∀ v, f (0,v) = (0,v)) :
    ∃ g : E × B → E × B, AnalyticAt ℝ g (0,b) ∧ g (0,b) = (0,b) ∧
      ∀ᶠ z in 𝓝 (0,b), f (g z) = z := by
  let D := fderiv ℝ f (0,b)
  have h : Function.Injective D.toLinearMap := partial_injective hf he hb
  let L := LinearEquiv.ofBijective D.toLinearMap ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  let i := L.toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap (0,b) := hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hx : (0,b) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hd
  have hr : R (0,b) = (0,b) := hb b
  refine ⟨R.symm, ?_, ?_, ?_⟩
  · have ht : AnalyticAt ℝ R.symm (R (0,b)) := by
      obtain ⟨p,hp⟩ := hf
      apply (R.hasFPowerSeriesAt_symm hx hp (i := i) ?_).analyticAt
      apply (continuousMultilinearCurryFin1 ℝ (E × B) (E × B)).injective
      exact hp.fderiv_eq.symm.trans ((continuousMultilinearCurryFin1 ℝ (E × B) (E × B)).apply_symm_apply i.toContinuousLinearMap).symm
    rwa [hr] at ht
  · simpa only [hr] using R.left_inv hx
  · have hx' := R.map_source hx
    rw [hr] at hx'
    filter_upwards [R.open_target.mem_nhds hx'] with z hz
    exact R.right_inv hz

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
theorem left_part {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {z : A} {f : A → E × B} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => (f t).1) z :=
  ((ContinuousLinearMap.fst ℝ E B).analyticAt _).comp h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
theorem right_part {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {z : A} {f : A → E × B} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => (f t).2) z :=
  ((ContinuousLinearMap.snd ℝ E B).analyticAt _).comp h

end SpectralPairs