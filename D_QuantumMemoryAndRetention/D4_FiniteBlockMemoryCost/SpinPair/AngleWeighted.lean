import PowerIntegral
import AngleTilt

noncomputable section
namespace AngleWeighted
open Real Filter Topology AngleContact

theorem shift_eq {c s R r u θ : ℝ} (e : Interior c s R)
    (hr : 0 < r) (hu : 0 < u) (hw : R = r*Real.exp (-u))
    (ha : 0 ≤ θ) (small : θ < π/2) (H x y : ℝ) (k : ℕ) :
    iteratedDeriv k (AngleTilt.shift c s r R H x y u θ) 0 =
    AngleMoment.integral c s R H x y u θ (fun v => (AngleAffine.Z v)^k) :=
  AngleTilt.shift_deriv e hr hu hw ha small H x y k

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s R r x y H lam : ι → ℝ} {θ L Λ : ℝ}

theorem shift_limit (ha : 0 < θ) (small : θ < π/2) (positive : ∀ n, 0 < lam n)
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (hr : ∀ n, 0 < r n) (hw : ∀ n, R n = r n*Real.exp (-(lam n))) (k : ℕ) :
    Tendsto (fun n => iteratedDeriv k
      (AngleTilt.shift (c n) (s n) (r n) (R n) (H n) (x n) (y n) (lam n) θ) 0) l
      (𝓝 (Real.exp (Λ-1/3) * iteratedDeriv k AiryEquation.value Λ)) := by
  apply (power_limit ha small positive interior size lo up left right zero four one two three k).congr'
  exact Eventually.of_forall fun n =>
    (shift_eq (interior n) (hr n) (positive n) (hw n) ha.le small (H n) (x n) (y n) k).symm

end AngleWeighted