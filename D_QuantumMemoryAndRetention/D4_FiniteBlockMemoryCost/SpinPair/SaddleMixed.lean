import SaddleScore

noncomputable section
namespace SaddleResponse
open Real Filter Topology Set MeasureTheory AngleContact
open ArcDifferential (Coord)
set_option maxHeartbeats 1700000

def volumeFactor (L : ℝ) (m : List Coord) := (m.map (width L)).prod
def Data.weights (p : Data) (m : List Coord) (v : ℝ) := (m.map (fun d => p.score d v)).prod
def Data.product (p : Data) (m : List Coord) := (m.map p.coeff).prod
def Data.mixed (p : Data) (θ : ℝ) (m : List Coord) :=
  ∫ v : ℝ, p.weights m v * p.cutExp θ v

variable {p : Data} {L v θ : ℝ}

theorem width_nonneg (h : 0 < L) (d : Coord) : 0 ≤ width L d := by unfold width; positivity

theorem volume_nonneg (h : 0 < L) (m : List Coord) : 0 ≤ volumeFactor L m := by
  induction m with
  | nil => exact zero_le_one
  | cons d m ih => exact mul_nonneg (width_nonneg h d) ih

theorem Regular.product_bound (h : Regular p L) (hL : 0 < L) (m : List Coord) :
    |p.product m| ≤ volumeFactor L m := by
  induction m with
  | nil => simp [Data.product,volumeFactor]
  | cons d m ih =>
    change |p.coeff d * p.product m| ≤ width L d * volumeFactor L m
    rw [abs_mul]
    exact mul_le_mul (h.coeff d) ih (abs_nonneg _) (width_nonneg hL d)

theorem Regular.weights_bound (h : Regular p L) (hL : 0 < L) (m : List Coord)
    (ht : |p.t*v| < π/2) :
    ‖p.weights m v - (p.product m:ℂ)*monomial m.length v‖ ≤
      p.t * volumeFactor L m * (1+L) * m.length * |v|^(m.length+1) := by
  induction m with
  | nil => simp [Data.weights,Data.product,monomial]
  | cons d m ih =>
    have hp := p.pos
    have hv := volume_nonneg hL m
    have hw := width_nonneg hL d
    have w := h.estimate d ht
    have a : p.weights (d::m) v - (p.product (d::m):ℂ)*monomial (d::m).length v =
        p.score d v * (p.weights m v - (p.product m:ℂ)*monomial m.length v) +
        (p.score d v - (p.coeff d:ℂ)*monomial 1 v) * ((p.product m:ℂ)*monomial m.length v) := by
      simp only [Data.weights,Data.product,List.map_cons,List.prod_cons,List.length_cons,
        Complex.ofReal_mul,monomial,pow_succ]
      ring
    have b : ‖(p.product m:ℂ)*monomial m.length v‖ ≤ volumeFactor L m * |v|^m.length := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_monomial]
      exact mul_le_mul_of_nonneg_right (h.product_bound hL m) (by positivity)
    rw [a]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul w.1 ih (norm_nonneg _) (by positivity))
      (mul_le_mul w.2 b (norm_nonneg _) (by positivity))).trans_eq
    rw [show volumeFactor L (d::m) = width L d * volumeFactor L m from rfl,List.length_cons]
    push_cast
    ring

theorem cut_bound (p : Data) (hθ : θ < π/2) (v : ℝ) :
    ‖p.cutExp θ v‖ ≤ AngleVertical.majorant v := by
  by_cases h : p.t*v ∈ Ioc (-θ) θ
  · rw [Data.cutExp,indicator_of_mem h,mul_div_cancel_left₀ _ p.pos.ne']
    exact AngleMoment.norm_scaled p.inside p.large p.range.1 p.range.2 p.scale.ge
      ((abs_le.mpr ⟨h.1.le,h.2⟩).trans_lt hθ) p.x
  rw [Data.cutExp,indicator_of_notMem h,norm_zero]
  exact (exp_pos _).le

theorem Data.cut_measurable (p : Data) (θ : ℝ) : Measurable (p.cutExp θ) := by
  have e : Measurable (fun w => Complex.exp (p.exponent (w/p.t))) := by
    unfold exponent AngleCubic.delta AngleLocal.phase AngleLocal.leftArg AngleLocal.rightArg
      AngleCircle.position
    fun_prop
  exact (e.indicator measurableSet_Ioc).comp (show Measurable (fun v => p.t*v) by fun_prop)

theorem Data.weights_measurable (p : Data) (m : List Coord) : Measurable (p.weights m) := by
  induction m with
  | nil => exact (show Measurable (fun _ : ℝ => (1:ℂ)) from measurable_const)
  | cons d m ih =>
    have u : Measurable (p.score d) := by
      unfold score phase AngleLocal.phase AngleLocal.leftArg AngleLocal.rightArg AngleCircle.position
      fun_prop
    exact u.mul ih

theorem Data.monomial_integrable (p : Data) (hθ : θ < π/2) (k : ℕ) :
    Integrable (fun v => monomial k v * p.cutExp θ v) := by
  apply (AngleMoment.gaussian_power k).mono'
  · exact ((show Measurable (monomial k) by unfold monomial; fun_prop).mul
      (p.cut_measurable θ)).aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    rw [norm_mul,norm_monomial]
    exact mul_le_mul_of_nonneg_left (cut_bound p hθ v) (by positivity)

def weightLoss (L : ℝ) (m : List Coord) :=
  volumeFactor L m * (1+L) * m.length *
    (∫ v : ℝ, |v|^(m.length+1) * AngleVertical.majorant v)

theorem Regular.integral_bound (h : Regular p L) (hL : 0 < L) (hθ : θ < π/2) (m : List Coord) :
    ‖p.mixed θ m - (p.product m:ℂ) * p.moment θ m.length‖ ≤ p.t * weightLoss L m := by
  let A := fun v => p.weights m v * p.cutExp θ v
  let B := fun v => (p.product m:ℂ) * (monomial m.length v * p.cutExp θ v)
  let K := p.t * volumeFactor L m * (1+L) * m.length
  have hp := p.pos
  have hv := volume_nonneg hL m
  have hk : 0 ≤ K := by unfold K; positivity
  have v (v : ℝ) :
      ‖A v - B v‖ ≤ K * (|v|^(m.length+1) * AngleVertical.majorant v) := by
    unfold A B
    rw [← mul_assoc,← sub_mul,norm_mul,← mul_assoc K]
    by_cases a : p.t*v ∈ Ioc (-θ) θ
    · exact mul_le_mul (h.weights_bound hL m ((abs_le.mpr ⟨a.1.le,a.2⟩).trans_lt hθ))
        (cut_bound p hθ v) (norm_nonneg _) (by positivity)
    rw [Data.cutExp,indicator_of_notMem a,norm_zero,mul_zero,AngleVertical.majorant]
    positivity
  have t := (AngleMoment.gaussian_power (m.length+1)).const_mul K
  have j : Integrable B := (p.monomial_integrable hθ m.length).const_mul _
  have r : Integrable (fun v => A v-B v) :=
    t.mono' (((p.weights_measurable m).mul (p.cut_measurable θ)).aestronglyMeasurable.sub
      j.aestronglyMeasurable) (Eventually.of_forall v)
  have i : Integrable A := (r.add j).congr (Eventually.of_forall fun x => sub_add_cancel (A x) (B x))
  have u := norm_integral_le_of_norm_le t (Eventually.of_forall v)
  rw [integral_sub i j,integral_const_mul] at u
  rw [integral_const_mul] at u
  exact u.trans_eq (by unfold K weightLoss; ring)

end SaddleResponse

