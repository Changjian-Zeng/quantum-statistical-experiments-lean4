import AngleQuartic

noncomputable section
namespace AngleCubic
open AngleQuartic AngleContact Real Filter Topology
open Complex (I)

def delta (c s R H x y t : ℝ) :=
  AngleLocal.phase c s R H (H*x) (H*y) t - AngleLocal.phase c s R H (H*x) (H*y) 0

def target (Λ v : ℝ) := ((-(v^2):ℝ):ℂ) + (((Λ-1)*v + v^3/3:ℝ):ℂ) * I

variable {ι : Type*} {l : Filter ι} {c s R x y H lam : ι → ℝ} {L Λ : ℝ}

theorem small_angle (zero : Tendsto lam l (𝓝 0)) (v : ℝ) :
    ∀ᶠ n in l, |lam n*v| ≤ π/4 := by
  have h : Tendsto (fun n => |lam n*v|) l (𝓝 0) := by
    simpa using (zero.mul_const v).abs
  exact (h.eventually_lt_const (by positivity : (0:ℝ) < π/4)).mono fun _ e => e.le

theorem leading_limit {a b d : ι → ℝ} (one : Tendsto a l (𝓝 (Λ-1)))
    (two : Tendsto b l (𝓝 2)) (three : Tendsto d l (𝓝 (-2))) (v : ℝ) :
    Tendsto (fun n => leading (a n*v) (b n*v^2) (d n*v^3)) l (𝓝 (target Λ v)) := by
  have u := (((two.mul_const (v^2)).neg.div_const 2).ofReal)
  have z := (((one.mul_const v).sub ((three.mul_const (v^3)).div_const 6)).ofReal.mul_const I)
  have e := u.add z
  rw [show -(2*v^2)/2 = -(v^2) by ring,
    show (Λ-1)*v - -2*v^3/6 = (Λ-1)*v + v^3/3 by ring] at e
  exact e

theorem phase_limit
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (v : ℝ) :
    Tendsto (fun n => delta (c n) (s n) (R n) (H n) (x n) (y n) (lam n*v))
      l (𝓝 (target Λ v)) := by
  let f := fun n => delta (c n) (s n) (R n) (H n) (x n) (y n) (lam n*v)
  let g := fun n => leading ((H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n)*v)
    ((H n*d₂ (c n) (s n) (y n) (R n)*lam n^2)*v^2)
    ((H n*d₃ (c n) (s n) (y n) (R n)*lam n^3)*v^3)
  have h : Tendsto (fun n => errorBound L * (H n * lam n^4) * v^4) l (𝓝 0) := by
    simpa using (four.const_mul (errorBound L)).mul_const (v^4)
  have err : Tendsto (fun n => f n - g n) l (𝓝 0) := by
    apply squeeze_zero_norm' _ h
    filter_upwards [left,right,small_angle zero v] with n hn hm ht
    exact scaled_bound (interior n) (size n) (lo n) (up n) hn hm ht (x n)
  have u : Tendsto g l (𝓝 (target Λ v)) := leading_limit one two three v
  simpa only [sub_add_cancel,zero_add] using err.add u

theorem exp_limit
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (v : ℝ) :
    Tendsto (fun n => Complex.exp
      (delta (c n) (s n) (R n) (H n) (x n) (y n) (lam n*v)))
      l (𝓝 (Complex.exp (target Λ v))) :=
  (phase_limit interior size lo up left right zero four one two three v).cexp

end AngleCubic