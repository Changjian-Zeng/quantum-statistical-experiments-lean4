import BlockTest
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A B : Mat m} {X Z : Mat 3} {w : Fin 3 → ℝ}

theorem split_rank {v : ℝ} (p : Support A B X w) (u : Fin 3)
    (h : ∀ i, i ≠ u → rootsAt p 0 i = v) :
    ∃ x y : Fin 3 → ℂ, ∀ i j, normalized X w i j =
      (if i = j then (v : ℂ) else 0) + x i*y j := by
  let H := halfPower w 0
  let M := turn H X
  have hM : M.IsHermitian := (scaled_pos p 0).isHermitian
  let U := hM.eigenvectorUnitary.val
  let g := fun i => (rootsAt p 0 i : ℂ)
  have de : diagonal g = (v : ℂ) • (1 : Mat 3) + single u u (g u - v) := by
    ext i j
    by_cases e : i = j
    · subst j
      by_cases a : i = u
      · subst i; simp
      · simp [g, Ne.symm a,h _ a]
    · by_cases a : u = i
      · subst i; simp [e]
      · simp [e,a]
  have e : M = turn U (diagonal g) := hM.spectral_theorem
  have hU : Uᴴ * U = 1 := hM.eigenvectorUnitary.property.1
  have me : M = (v : ℂ) • (1 : Mat 3) + U * single u u (g u - v) * Uᴴ := by
    rw [e,de,turn,Matrix.mul_add,Matrix.add_mul]
    exact congrArg (fun Z => Z + _) (turn_scalar hU _)
  have sm (i j : Fin 3) :
      M i j = (if i = j then (v : ℂ) else 0) + U i u * (g u - v) * Uᴴ u j := by
    rw [me, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    congr 1
    · split <;> simp
    · simp [Matrix.mul_apply, single_apply, ite_and]
  let f (i) : ℂ := (w i ^ (((0 : ℝ)-1)/2) : ℝ)
  have nz (i) : f i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (p.positive i) _).ne'
  have sqf (i) : f i * f i = (w i : ℂ)⁻¹ := by
    unfold f
    rw [← Complex.ofReal_mul, ← Real.rpow_add (p.positive i),
      show ((0:ℝ)-1)/2+(0-1)/2 = -1 by ring, Real.rpow_neg_one, Complex.ofReal_inv]
  refine ⟨fun i => f i * U i u * (g u - v),fun j => Uᴴ u j / f j,fun i j => ?_⟩
  have t := sm i j
  simp only [M,turn,H,halfPower,diagReal,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    Pi.star_apply,RCLike.star_def,Complex.conj_ofReal] at t
  change f i * X i j * f j = _ at t
  rw [normalized, diagonal_mul, ← sqf]
  apply mul_right_cancel₀ (nz j)
  rw [add_mul,mul_assoc _ (_ / _) _,div_mul_cancel₀ _ (nz j)]
  by_cases a : i = j
  · subst j
    simp only [↓reduceIte] at t ⊢
    linear_combination f i * t
  · simp only [ite_eq_right a] at t ⊢
    linear_combination f i * t

end SpectralPairs
