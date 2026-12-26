import OrbitQuotient

noncomputable section
namespace AngleCubic
open AngleContact AngleCircle Real Filter Topology

variable {ι : Type*} {l : Filter ι} {c s R x y H lam : ι → ℝ}
  {N i j : ι → ℕ} {L Λ : ℝ}

theorem real_limit
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (v : ℝ) :
    Tendsto (fun n => (Complex.exp
      (delta (c n) (s n) (R n) (H n) (x n) (y n) (lam n*v))).re)
      l (𝓝 (Real.exp (-(v^2)) * Real.cos ((Λ-1)*v + v^3/3))) := by
  rw [← target_real]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (exp_limit interior size lo up left right zero four one two three v)

theorem profile_limit
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (side : ∀ n, j n ≤ N n) (size : ∀ n, 0 < N n)
    (ix : ∀ n, (i n:ℝ)=(N n:ℝ)*x n) (jy : ∀ n, (j n:ℝ)=(N n:ℝ)*y n)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => (N n:ℝ)*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => (N n:ℝ)*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => (N n:ℝ)*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => (N n:ℝ)*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (v : ℝ) :
    Tendsto (fun n => (orbit (c n) (s n) (R n) (N n) (i n) (j n) (lam n*v)).re /
      center (c n) (s n) (R n) (N n) (j n))
      l (𝓝 (Real.exp (-(v^2)) * Real.cos ((Λ-1)*v + v^3/3))) := by
  have pos (n) : 0 < (N n:ℝ) := by exact_mod_cast size n
  have lo (n) : 0 ≤ y n := by
    have p : 0 ≤ (N n:ℝ) * y n := by rw [← jy n]; positivity
    exact nonneg_of_mul_nonneg_right p (pos n)
  have up (n) : y n ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pos n)
    rw [← jy n,mul_one]
    exact_mod_cast side n
  apply (real_limit interior pos lo up left right zero four one two three v).congr'
  filter_upwards [small_angle zero v] with n ht
  exact real_ratio (interior n) (side n) (ix n) (jy n)
    (ht.trans_lt (by linarith only [Real.pi_pos]))

end AngleCubic