import AngularFactors

noncomputable section
namespace AngleJets
open AngleContact AngleLocal Real Filter Topology
open Complex (I)

def slope (c s r h x y t : ℝ) : ℂ :=
  I * h * ((1-(y:ℂ))*leftRate c s r t - (y:ℂ)*rightRate c s r t - (x:ℂ))

def bend (c s r h y t : ℝ) : ℂ :=
  Complex.I ^ 2 * h * ((1-(y:ℂ))*leftBend c s r t - (y:ℂ)*rightBend c s r t)

def turn (c s r h y t : ℝ) : ℂ :=
  Complex.I ^ 3 * h * ((1-(y:ℂ))*leftBend c s r t*(1-2*leftRate c s r t) -
    (y:ℂ)*rightBend c s r t*(1+2*rightRate c s r t))

variable {c s r t : ℝ}

theorem arc_near (ht : |t| < π/2) : ∀ᶠ u in 𝓝 t, |u| < π/2 :=
  continuous_abs.continuousAt.tendsto.eventually_lt_const ht

theorem angular_first (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (AngleLocal.phase c s r h (h*x) (h*y)) (slope c s r h x y t) t := by
  have a := (left_log e ht).const_mul ((h-h*y:ℝ):ℂ)
  have b := (right_log e ht).const_mul ((h*y:ℝ):ℂ)
  have d := ((angular_unit t).const_add (Real.log r:ℂ)).const_mul ((h*x:ℝ):ℂ)
  convert! (a.add b).sub d using 1
  unfold slope
  push_cast
  ring

theorem angular_second (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (deriv (AngleLocal.phase c s r h (h*x) (h*y))) (bend c s r h y t) t := by
  have d : HasDerivAt (slope c s r h x y) (bend c s r h y t) t := by
    have a := (left_rate e ht).const_mul (1-(y:ℂ))
    have b := (right_rate e ht).const_mul (y:ℂ)
    have e' : bend c s r h y t = I*h * ((1-(y:ℂ))*(I * leftBend c s r t) -
        (y:ℂ)*(I * rightBend c s r t)) := by unfold bend; ring
    rw [e']
    exact (((a.sub b).sub_const (x:ℂ)).const_mul (I*h))
  apply d.congr_of_eventuallyEq
  filter_upwards [arc_near ht] with u hu
  exact (angular_first e hu h x y).deriv

theorem angular_third (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (deriv (deriv (AngleLocal.phase c s r h (h*x) (h*y))))
      (turn c s r h y t) t := by
  have d : HasDerivAt (bend c s r h y) (turn c s r h y t) t := by
    have a := (left_bend e ht).const_mul (1-(y:ℂ))
    have b := (right_bend e ht).const_mul (y:ℂ)
    have e' : turn c s r h y t = Complex.I ^ 2*h *
        ((1-(y:ℂ))*(I * leftBend c s r t * (1-2*leftRate c s r t)) -
        (y:ℂ)*(I * rightBend c s r t * (1+2*rightRate c s r t))) := by unfold turn; ring
    rw [e']
    exact (a.sub b).const_mul (Complex.I ^ 2*h)
  apply d.congr_of_eventuallyEq
  filter_upwards [arc_near ht] with u hu
  exact (angular_second e hu h x y).deriv

theorem full_first (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (fullPhase c s r h (h*x) (h*y)) (slope c s r h x y t) t :=
  (angular_first e ht h x y).const_add _

theorem full_second (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (deriv (fullPhase c s r h (h*x) (h*y))) (bend c s r h y t) t := by
  apply (angular_second e ht h x y).congr_of_eventuallyEq
  filter_upwards [arc_near ht] with u hu
  rw [(full_first e hu h x y).deriv,(angular_first e hu h x y).deriv]

theorem full_third (e : Interior c s r) (ht : |t| < π/2) (h x y : ℝ) :
    HasDerivAt (deriv (deriv (fullPhase c s r h (h*x) (h*y)))) (turn c s r h y t) t := by
  apply (angular_third e ht h x y).congr_of_eventuallyEq
  filter_upwards [arc_near ht] with u hu
  rw [(full_second e hu h x y).deriv,(angular_second e hu h x y).deriv]

end AngleJets