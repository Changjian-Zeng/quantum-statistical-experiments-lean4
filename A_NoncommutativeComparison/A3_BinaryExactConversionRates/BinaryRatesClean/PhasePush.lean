import MixLabel

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

variable {J : Type} [Fintype J]

def pushLabel (f : L → J) (i : PhaseLabel L) : PhaseLabel J where
  pick w := f (i.pick w)
  meas j := by
    have e : {w | f (i.pick w) = j} = ⋃ a ∈ {a | f a = j}, {w | i.pick w = a} := by
      ext w
      simp
    rw [e]
    exact MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun _ => i.meas a))

theorem pull_value (f : L → J) (i : PhaseLabel L) (g : J → ℝ) :
    CircleLimits.slope (freq (pushLabel f i)) g =
      CircleLimits.slope (freq i) (fun x => g (f x)) := by
  unfold CircleLimits.slope
  rw [← integral_freq,← integral_freq]
  rfl

theorem add_slope (p q y : L → ℝ) (a b : ℝ) : CircleLimits.slope (a • p + b • q) y =
    a * CircleLimits.slope p y + b * CircleLimits.slope q y := by
  simp only [CircleLimits.slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]


theorem push_identity (f : L → J) (k : PhaseLabel L) (i j : PhaseLabel J)
    (p q : J → L) (u : ∀ x, f (p x) = x) (v : ∀ x, f (q x) = x)
    (a b : ℝ) (eq : freq k = a • freq (pushLabel p i) + b • freq (pushLabel q j)) :
    freq (pushLabel f k) = a • freq i + b • freq j := by
  classical
  have t (g : J → ℝ) : CircleLimits.slope (freq (pushLabel f k)) g =
      a * CircleLimits.slope (freq i) g + b * CircleLimits.slope (freq j) g := by
    rw [pull_value,eq]
    rw [add_slope,pull_value,pull_value]
    simp only [u,v]
  funext x
  simpa [CircleLimits.slope] using t (fun l => if l = x then 1 else 0)

theorem flat_slope (i : PhaseLabel L) (c : ℝ) :
    CircleLimits.slope (freq i) (fun _ => c) = c := by
  rw [CircleLimits.slope,← Finset.sum_mul,freq_total,one_mul]

end CircleRead
#print axioms CircleRead.pushLabel
#print axioms CircleRead.pull_value
#print axioms CircleRead.push_identity
#print axioms CircleRead.flat_slope
#print axioms CircleRead.add_slope
