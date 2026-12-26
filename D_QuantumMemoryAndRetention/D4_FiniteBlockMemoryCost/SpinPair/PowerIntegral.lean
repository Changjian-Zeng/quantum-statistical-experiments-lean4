import AffineVertical

noncomputable section
namespace AngleWeighted
open Real Filter Topology AngleContact

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s R x y H lam : ι → ℝ} {θ L Λ : ℝ}

theorem power_limit (ha : 0 < θ) (small : θ < π/2) (positive : ∀ n, 0 < lam n)
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2))) (k : ℕ) :
    Tendsto (fun n => AngleMoment.integral (c n) (s n) (R n) (H n) (x n) (y n)
      (lam n) θ (fun v => (AngleAffine.Z v)^k)) l
      (𝓝 (Real.exp (Λ-1/3) * iteratedDeriv k AiryEquation.value Λ)) := by
  rw [← vertical_eq]
  refine AngleMoment.moment_limit (A := fun _ v => (AngleAffine.Z v)^k) (C := 1) (d := k)
    ha small positive interior size lo up left right zero four one two three
    (fun _ => power_measurable k) ?_ (fun v => tendsto_const_nhds)
  exact Eventually.of_forall fun _ v _ => by rw [one_mul]; exact power_bound k v

end AngleWeighted