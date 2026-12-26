import AngleTilt
import AiryEquation

noncomputable section
namespace AngleLogTilt
open Real Filter Topology

def Regular (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, k < 3 → Differentiable ℝ (iteratedDeriv k f)

def U (f : ℝ → ℝ) (k : ℕ) (x : ℝ) := iteratedDeriv k f x / f x

variable {f : ℝ → ℝ} {x : ℝ}

theorem Regular.diff (h : Regular f) : Differentiable ℝ f := by
  simpa using h 0 (by decide)

theorem Regular.near (h : Regular f) (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
  (h.diff x).continuousAt.eventually_ne hx

theorem U_deriv (h : Regular f) (hx : f x ≠ 0) {k : ℕ} (hk : k < 3) :
    HasDerivAt (U f k) (U f (k+1) x-U f k x*U f 1 x) x := by
  convert! ((h k hk x).hasDerivAt.div (h.diff x).hasDerivAt hx) using 1
  simp only [U,iteratedDeriv_succ,iteratedDeriv_zero]
  field_simp

theorem first (h : Regular f) (hx : f x ≠ 0) :
    HasDerivAt (fun y => log (f y)) (U f 1 x) x := by
  simpa only [U,iteratedDeriv_succ,iteratedDeriv_zero] using! (h.diff x).hasDerivAt.log hx

theorem second (h : Regular f) (hx : f x ≠ 0) :
    HasDerivAt (deriv (fun y => log (f y))) (U f 2 x-U f 1 x*U f 1 x) x := by
  apply (U_deriv h hx (k := 1) (by decide)).congr_of_eventuallyEq
  filter_upwards [h.near hx] with y hy
  exact (first h hy).deriv

theorem third (h : Regular f) (hx : f x ≠ 0) :
    HasDerivAt (deriv (deriv (fun y => log (f y))))
      (U f 3 x-U f 2 x*U f 1 x-2*U f 1 x*(U f 2 x-U f 1 x*U f 1 x)) x := by
  have a := U_deriv h hx (k := 1) (by decide)
  have b := U_deriv h hx (k := 2) (by decide)
  have e := b.sub (a.mul a)
  have m : U f 3 x-U f 2 x*U f 1 x-2*U f 1 x*(U f 2 x-U f 1 x*U f 1 x) =
      U f (2+1) x-U f 2 x*U f 1 x-
        ((U f (1+1) x-U f 1 x*U f 1 x)*U f 1 x +
          U f 1 x*(U f (1+1) x-U f 1 x*U f 1 x)) := by ring
  rw [m]
  apply e.congr_of_eventuallyEq
  filter_upwards [h.near hx] with y hy
  exact (second h hy).deriv

end AngleLogTilt