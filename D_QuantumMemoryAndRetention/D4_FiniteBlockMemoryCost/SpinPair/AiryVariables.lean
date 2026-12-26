import AiryWindow

noncomputable section
namespace AiryMixed
open Set Filter Topology

abbrev Field3 := ℝ → ℝ → ℝ → ℝ

def dt (f : Field3) (t x y : ℝ) := deriv (fun u => f u x y) t

def dx (f : Field3) (t x y : ℝ) := deriv (fun u => f t u y) x

def dy (f : Field3) (t x y : ℝ) := deriv (fun u => f t x u) y

def plane (f : Field3) (t x y : ℝ) : Prop :=
  (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun u => f t u z) x) ∧
  DifferentiableAt ℝ (fun u => f t x u) y ∧
  DifferentiableAt ℝ (fun u => dx f t x u) y

def along (f : Field3) (t x y : ℝ) : Prop :=
  (∀ᶠ r in 𝓝 t, plane f r x y) ∧
  DifferentiableAt ℝ (fun u => f u x y) t ∧
  DifferentiableAt ℝ (fun u => dx f u x y) t ∧
  DifferentiableAt ℝ (fun u => dy f u x y) t ∧
  DifferentiableAt ℝ (fun u => dy (dx f) u x y) t

def composite (A : ℝ → ℝ) (f e : Field3) (t x y : ℝ) := Real.log (A (f t x y)) + e t x y

variable {f : Field3} {t x y : ℝ}

theorem along.plane_at (h : along f t x y) : plane f t x y := h.1.self_of_nhds

theorem plane.x_at (h : plane f t x y) : HasDerivAt (fun u => f t u y) (dx f t x y) x :=
  (h.1.self_of_nhds).hasDerivAt

theorem plane.y_at (h : plane f t x y) : HasDerivAt (fun u => f t x u) (dy f t x y) y :=
  h.2.1.hasDerivAt

theorem plane.xy_at (h : plane f t x y) :
    HasDerivAt (fun u => dx f t x u) (dy (dx f) t x y) y := h.2.2.hasDerivAt

theorem along.t_at (h : along f t x y) : HasDerivAt (fun u => f u x y) (dt f t x y) t :=
  h.2.1.hasDerivAt

theorem along.xt_at (h : along f t x y) :
    HasDerivAt (fun u => dx f u x y) (dt (dx f) t x y) t := h.2.2.1.hasDerivAt

theorem along.yt_at (h : along f t x y) :
    HasDerivAt (fun u => dy f u x y) (dt (dy f) t x y) t := h.2.2.2.1.hasDerivAt

theorem along.xyt_at (h : along f t x y) :
    HasDerivAt (fun u => dy (dx f) u x y) (dt (dy (dx f)) t x y) t := h.2.2.2.2.hasDerivAt

end AiryMixed
