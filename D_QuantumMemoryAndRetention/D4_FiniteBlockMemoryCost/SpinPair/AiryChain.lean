import AiryInterval

noncomputable section
namespace AiryWindow
open AirySlope Filter Topology

variable {A B f : ℝ → ℝ} {x : ℝ}

def profile (A f : ℝ → ℝ) (x : ℝ) := Real.log (A (f x))

def first (A B f : ℝ → ℝ) (x : ℝ) := -g A B (f x) * deriv f x

def second (A B f : ℝ → ℝ) (x : ℝ) :=
  -dg A B (f x) * (deriv f x)^2 - g A B (f x) * deriv (deriv f) x

def third (A B f : ℝ → ℝ) (x : ℝ) :=
  -ddg A B (f x) * (deriv f x)^3 -
    dg A B (f x) * (3 * deriv f x * deriv (deriv f) x) -
    g A B (f x) * deriv (deriv (deriv f)) x

theorem profile_first (s : Solution A B) (hf : Differentiable ℝ f) (a : A (f x) ≠ 0) :
    HasDerivAt (profile A f) (first A B f x) x :=
  (first_log s a).comp x (hf x).hasDerivAt

theorem profile_second (s : Solution A B) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (a : A (f x) ≠ 0) :
    HasDerivAt (deriv (profile A f)) (second A B f x) x := by
  have h : HasDerivAt (first A B f) (second A B f x) x := by
    convert! (((g_deriv s a).comp x (hf x).hasDerivAt).neg.mul (hf' x).hasDerivAt) using 1
    simp only [second,Function.comp_apply,Pi.neg_apply]
    ring
  apply h.congr_of_eventuallyEq
  have c := (s.first (f x)).continuousAt.comp (hf x).continuousAt
  filter_upwards [c.eventually_ne a] with t ht
  exact (profile_first s hf ht).deriv

theorem profile_third (s : Solution A B) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hf'' : Differentiable ℝ (deriv (deriv f)))
    (a : A (f x) ≠ 0) :
    HasDerivAt (deriv (deriv (profile A f))) (third A B f x) x := by
  have h : HasDerivAt (second A B f) (third A B f x) x := by
    have l := ((dg_deriv s a).comp x (hf x).hasDerivAt).neg.mul ((hf' x).hasDerivAt.pow 2)
    have r := ((g_deriv s a).comp x (hf x).hasDerivAt).mul (hf'' x).hasDerivAt
    convert! l.sub r using 1
    norm_num [third]
    ring
  apply h.congr_of_eventuallyEq
  have c := (s.first (f x)).continuousAt.comp (hf x).continuousAt
  filter_upwards [c.eventually_ne a] with t ht
  exact (profile_second s hf hf' ht).deriv

end AiryWindow
