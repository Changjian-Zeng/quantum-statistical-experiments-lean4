import SmallGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

def tripleMap (x : ℝ) := 4*x^3 - 3*x

theorem triple_one : tripleMap 1 = 1 := by norm_num [tripleMap]

theorem triple_analytic : AnalyticAt ℝ tripleMap 1 :=
  (analyticAt_const.mul (analyticAt_id.pow 3)).sub (analyticAt_const.mul analyticAt_id)

theorem triple_deriv : deriv tripleMap 1 ≠ 0 := by
  have t : HasDerivAt tripleMap 9 1 := by
    unfold tripleMap
    convert (((hasDerivAt_id' (1:ℝ)).pow 3).const_mul 4).sub
      ((hasDerivAt_id' (1:ℝ)).const_mul 3) using 1
    norm_num
  rw [t.deriv]
  norm_num

def tripleInv := triple_analytic.hasStrictDerivAt.localInverse _ _ _ triple_deriv

theorem tripleInv_analytic : AnalyticAt ℝ tripleInv 1 := by
  have a := triple_analytic.analyticAt_localInverse triple_deriv
  rw [triple_one] at a
  exact a

theorem tripleInv_cancel : ∀ᶠ v in 𝓝 (1:ℝ), tripleInv (tripleMap v) = v :=
  triple_analytic.hasStrictDerivAt.eventually_left_inverse triple_deriv

theorem tripleInv_one : tripleInv 1 = 1 := by
  simpa only [triple_one] using tripleInv_cancel.self_of_nhds

def upperCubic (t s d : ℝ) :=
  let y := Real.sqrt (t^2 - 3*s)
  (t + 2*y*tripleInv ((2*t^3 - 9*t*s + 27*d)/(2*y^3)))/3

theorem upperCubic_zero {a : ℝ} (h : 0 < a) : upperCubic a 0 0 = a := by
  simp only [upperCubic,mul_zero,sub_zero,add_zero,Real.sqrt_sq h.le,
    div_self (show 2*a^3 ≠ 0 by positivity), tripleInv_one]
  ring

theorem triple_transform {t s d x v : ℝ} (hv : 0 < v) (hs : v^2 = t^2 - 3*s)
    (he : x^3 - t*x^2 + s*x - d = 0) :
    (2*t^3 - 9*t*s + 27*d)/(2*v^3) = tripleMap ((3*x-t)/(2*v)) := by
  unfold tripleMap
  field_simp
  linear_combination -108*he + (36*x-12*t)*hs

theorem upperCubic_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t s d : E → ℝ} {z : E} (ht : AnalyticAt ℝ t z) (hs : AnalyticAt ℝ s z)
    (hd : AnalyticAt ℝ d z) (a : 0 < t z) (b : s z = 0) (c : d z = 0) :
    AnalyticAt ℝ (fun i => upperCubic (t i) (s i) (d i)) z := by
  let y := fun i => Real.sqrt (t i ^ 2 - 3*s i)
  have p : 0 < t z ^ 2 - 3*s z := by simpa [b] using pow_pos a 2
  have hy : AnalyticAt ℝ y z := (analytic_sqrt_pos p).comp
    (f := fun i => t i ^ 2 - 3*s i) ((ht.pow 2).sub (analyticAt_const.mul hs))
  have y0 : y z = t z := by simp [y,b,Real.sqrt_sq a.le]
  let v := fun i => (2*t i^3 - 9*t i*s i + 27*d i)/(2*y i^3)
  have hv : AnalyticAt ℝ v z := by
    have num : AnalyticAt ℝ (fun i => 2*t i^3 - 9*t i*s i + 27*d i) z :=
      ((analyticAt_const.mul (ht.pow 3)).sub ((analyticAt_const.mul ht).mul hs)).add
        (analyticAt_const.mul hd)
    have den : AnalyticAt ℝ (fun i => 2*y i^3) z := analyticAt_const.mul (hy.pow 3)
    exact num.div den (by rw [y0]; positivity)
  have v0 : v z = 1 := by
    simp only [v,y0,b,c,mul_zero,sub_zero,add_zero]
    exact div_self (by positivity)
  have g : AnalyticAt ℝ tripleInv (v z) := v0.symm ▸ tripleInv_analytic
  have r : AnalyticAt ℝ (fun i => 2*y i) z := analyticAt_const.mul hy
  exact (ht.add (r.mul (g.comp hv))).div
    (show AnalyticAt ℝ (fun _ : E => (3:ℝ)) z from analyticAt_const) (by norm_num)

theorem upperCubic_exact {a : ℝ} (ha : 0 < a) {t s d x : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 a))
    (he : ∀ j, x j ^ 3 - t j * x j ^ 2 + s j * x j - d j = 0) :
    ∀ᶠ j in atTop, upperCubic (t j) (s j) (d j) = x j := by
  let v := fun j => Real.sqrt (t j^2 - 3*s j)
  have hw : Tendsto (fun j => t j^2 - 3*s j) atTop (𝓝 (a^2)) := by
    simpa using (ht.pow 2).sub (hs.const_mul 3)
  have hv : Tendsto v atTop (𝓝 a) := by simpa [v, Real.sqrt_sq ha.le] using hw.sqrt
  have f : Tendsto (fun j => (3*x j - t j)/(2*v j)) atTop (𝓝 1) := by
    have e : (3*a - a)/(2*a) = 1 := by field_simp; ring
    have f := ((hx.const_mul 3).sub ht).div (hv.const_mul 2) (by positivity)
    rw [e] at f
    exact f
  filter_upwards [f.eventually tripleInv_cancel, hw.eventually (lt_mem_nhds (pow_pos ha 2)),
    hv.eventually (lt_mem_nhds ha)] with j hj hj' hj''
  have eq : v j^2 = t j^2 - 3*s j := Real.sq_sqrt hj'.le
  change (_ + 2 * v j * tripleInv (_ / (2 * v j ^ 3))) / 3 = _
  rw [triple_transform hj'' eq (he j), hj, mul_div_cancel₀ _ (by positivity : 2*v j ≠ 0)]
  ring

end SpectralPairs
