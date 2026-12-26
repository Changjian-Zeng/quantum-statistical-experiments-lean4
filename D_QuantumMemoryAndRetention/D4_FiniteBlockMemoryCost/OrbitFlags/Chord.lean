import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Real Set
namespace QRate

theorem chord_num {t x : ℝ} (ht : 1 < t) (hx : 0 ≤ x) :
    0 ≤ t * cosh (t*x) * sinh x - sinh (t*x) * cosh x := by
  let f (y : ℝ) := t * cosh (t*y) * sinh y - sinh (t*y) * cosh y
  have hd (y : ℝ) : HasDerivAt f ((t^2-1)*sinh (t*y)*sinh y) y := by
    have h : HasDerivAt (fun z : ℝ => t*z) t y := by
      simpa using (hasDerivAt_id' y).const_mul t
    convert (((h.cosh.const_mul t).mul (hasDerivAt_sinh y)).sub
      (h.sinh.mul (hasDerivAt_cosh y))) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ =>
      (hd y).continuousAt.continuousWithinAt) (fun y _ =>
      (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hd y).deriv]
    exact mul_nonneg (mul_nonneg (by nlinarith)
      (sinh_nonneg_iff.mpr (mul_nonneg (by linarith) hy.le))) (sinh_nonneg_iff.mpr hy.le)
  simpa [f] using hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx) hx

theorem chord_ratio {t : ℝ} (ht : 1 < t) :
    MonotoneOn (fun x => sinh (t*x) / sinh x) (Ioi (0:ℝ)) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun z => sinh (t*z) / sinh z)
      ((t * cosh (t*x) * sinh x - sinh (t*x) * cosh x) / sinh x ^ 2) x := by
    have h : HasDerivAt (fun z : ℝ => t*z) t x := by
      simpa using (hasDerivAt_id' x).const_mul t
    convert h.sinh.div (hasDerivAt_sinh x) (sinh_pos_iff.mpr hx).ne' using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt) (fun x hx =>
    (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd x hp).deriv]
  exact div_nonneg (chord_num ht hp.le) (sq_nonneg _)

theorem chord_tangent {t u x : ℝ} (ht : 1 < t) (hu : 0 < u) (hx : 0 ≤ x) :
    cosh (t*u) - t * (sinh (t*u) / sinh u) * cosh u ≤
    cosh (t*x) - t * (sinh (t*u) / sinh u) * cosh x := by
  let k := sinh (t*u) / sinh u
  let f (y : ℝ) := cosh (t*y) - t * k * cosh y
  have hd (y : ℝ) : HasDerivAt f (t * (sinh (t*y) - k * sinh y)) y := by
    have h : HasDerivAt (fun z : ℝ => t*z) t y := by
      simpa using (hasDerivAt_id' y).const_mul t
    convert h.cosh.sub ((hasDerivAt_cosh y).const_mul (t*k)) using 1
    ring
  have htp : 0 ≤ t := by linarith
  change f u ≤ f x
  rcases le_total x u with hxu|hux
  · have hm : AntitoneOn f (Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y _ =>
        (hd y).continuousAt.continuousWithinAt) (fun y _ =>
        (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Icc, mem_Ioo] at hy
      rw [(hd y).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos htp (sub_nonpos.mpr
        ((div_le_iff₀ (sinh_pos_iff.mpr hy.1)).mp
          (chord_ratio ht (mem_Ioi.mpr hy.1) (mem_Ioi.mpr hu) hy.2.le)))
    exact hm ⟨hx,hxu⟩ ⟨hu.le,le_rfl⟩ hxu
  · have hm : MonotoneOn f (Ici u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ =>
        (hd y).continuousAt.continuousWithinAt) (fun y _ =>
        (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have yp := hu.trans hy
      rw [(hd y).deriv]
      exact mul_nonneg htp (sub_nonneg.mpr
        ((le_div_iff₀ (sinh_pos_iff.mpr yp)).mp
          (chord_ratio ht (mem_Ioi.mpr hu) (mem_Ioi.mpr yp) hy.le)))
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hux) hux

theorem chord_high {u a b h t : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (ht : 1 < t)
    (eq : cosh u = (1-h)*cosh a + h*cosh b) :
    cosh (t*u) ≤ (1-h)*cosh (t*a) + h*cosh (t*b) := by
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu, mul_zero, cosh_zero]
    linarith only [mul_le_mul_of_nonneg_left (one_le_cosh (t*a)) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (one_le_cosh (t*b)) hh]
  · have p := mul_le_mul_of_nonneg_left (chord_tangent ht hu ha) (sub_nonneg.mpr h1)
    have q := mul_le_mul_of_nonneg_left (chord_tangent ht hu hb) hh
    rw [eq] at p q
    linarith only [p,q]

theorem chord_low {u a b h t : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (ht : 0 < t) (ht' : t < 1)
    (eq : cosh u = (1-h)*cosh a + h*cosh b) :
    (1-h)*cosh (t*a) + h*cosh (t*b) ≤ cosh (t*u) := by
  have hp : 1 ≤ (1-h)*cosh (t*a) + h*cosh (t*b) := by
    linarith only [mul_le_mul_of_nonneg_left (one_le_cosh (t*a)) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (one_le_cosh (t*b)) hh]
  have hv := arcosh_nonneg hp
  have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht'
  have hm := chord_high hv (mul_nonneg ht.le ha) (mul_nonneg ht.le hb)
    hh h1 hi (cosh_arcosh hp)
  rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne', ← eq, cosh_le_cosh,
    abs_of_nonneg (mul_nonneg (inv_pos.mpr ht).le hv), abs_of_nonneg hu] at hm
  have h := mul_le_mul_of_nonneg_left hm ht.le
  rw [mul_inv_cancel_left₀ ht.ne'] at h
  rw [← cosh_arcosh hp]
  exact cosh_strictMonoOn.monotoneOn hv (mul_nonneg ht.le hu) h

end QRate
#print axioms QRate.chord_num
#print axioms QRate.chord_ratio
#print axioms QRate.chord_tangent
#print axioms QRate.chord_high
#print axioms QRate.chord_low
