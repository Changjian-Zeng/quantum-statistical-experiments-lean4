import AnchorTwinEdge

noncomputable section
namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def levelRead (ρ : A →ₐ[ℝ] ℝ) (u : A) (k : ℕ) : A →ₗ[ℝ] ℝ :=
  ((ρ u)^k)⁻¹ • ρ.toLinearMap

def levelTangent (ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ) (k : ℕ) : A →ₗ[ℝ] ℝ :=
  D + ((k : ℝ) / 2) • ν.toLinearMap

variable (ρ ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ) (u : A)

theorem level_read_eq (k : ℕ) (x : A) : levelRead ρ u k x = ρ x / (ρ u)^k := by
  change ((ρ u)^k)⁻¹ * ρ x = _
  rw [div_eq_mul_inv, mul_comm]

theorem level_tangent_eq (k : ℕ) (x : A) :
    levelTangent ν D k x = D x + (k : ℝ) / 2 * ν x := rfl

theorem level_read_shift (hu : ρ u ≠ 0) (k : ℕ) (x : A) :
    levelRead ρ u (k + 1) (u * x) = levelRead ρ u k x := by
  rw [level_read_eq, level_read_eq, map_mul, pow_succ', mul_div_mul_left _ _ hu]

theorem level_tangent_shift (hu : ν u = 1) (du : D u = -(1 / 2))
    (hd : ∀ a b, D (a * b) = ν a * D b + D a * ν b) (k : ℕ) (x : A) :
    levelTangent ν D (k + 1) (u * x) = levelTangent ν D k x := by
  rw [level_tangent_eq, level_tangent_eq, hd, map_mul ν, hu, du, Nat.cast_add, Nat.cast_one]
  ring

theorem level_read_mul (k j : ℕ) (x y : A) :
    levelRead ρ u (k + j) (x * y) = levelRead ρ u k x * levelRead ρ u j y := by
  rw [level_read_eq, level_read_eq, level_read_eq, map_mul, pow_add, div_mul_div_comm]

theorem level_tangent_mul (hd : ∀ a b, D (a * b) = ν a * D b + D a * ν b)
    (k j : ℕ) (x y : A) :
    levelTangent ν D (k + j) (x * y) =
      ν x * levelTangent ν D j y + levelTangent ν D k x * ν y := by
  rw [level_tangent_eq, level_tangent_eq, level_tangent_eq, hd, map_mul ν, Nat.cast_add]
  ring

theorem level_read_unit : levelRead ρ u 1 1 = (ρ u)⁻¹ := by
  rw [level_read_eq, map_one ρ, pow_one, one_div]

theorem level_tangent_unit (hd : ∀ a b, D (a * b) = ν a * D b + D a * ν b) :
    levelTangent ν D 1 1 = 1 / 2 := by
  have h := hd 1 1
  rw [one_mul, map_one ν] at h
  rw [level_tangent_eq, map_one ν, Nat.cast_one]
  linarith

theorem level_independent (F : ℕ → A →ₗ[ℝ] ℝ) (shift : ∀ k x, F (k + 1) (u * x) = F k x)
    {N : ℕ} (a : ℕ → A) (step : ∀ k, N ≤ k → a (k + 1) = u * a k)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) : F i (a i) = F j (a j) := by
  have aux (k : ℕ) (hk : N ≤ k) : F k (a k) = F N (a N) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [step k hk, shift, ih]
  exact (aux i hi).trans (aux j hj).symm

theorem level_read_independent (hu : ρ u ≠ 0)
    {N : ℕ} (a : ℕ → A) (step : ∀ k, N ≤ k → a (k + 1) = u * a k)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) :
    levelRead ρ u i (a i) = levelRead ρ u j (a j) :=
  level_independent u (levelRead ρ u) (level_read_shift ρ u hu) a step hi hj

theorem level_tangent_independent (hu : ν u = 1) (du : D u = -(1 / 2))
    (hd : ∀ a b, D (a * b) = ν a * D b + D a * ν b)
    {N : ℕ} (a : ℕ → A) (step : ∀ k, N ≤ k → a (k + 1) = u * a k)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) :
    levelTangent ν D i (a i) = levelTangent ν D j (a j) :=
  level_independent u (levelTangent ν D) (level_tangent_shift ν D u hu du hd) a step hi hj

end AnchorRates

#print axioms AnchorRates.levelRead
#print axioms AnchorRates.levelTangent
#print axioms AnchorRates.level_read_eq
#print axioms AnchorRates.level_tangent_eq
#print axioms AnchorRates.level_read_shift
#print axioms AnchorRates.level_tangent_shift
#print axioms AnchorRates.level_read_mul
#print axioms AnchorRates.level_tangent_mul
#print axioms AnchorRates.level_read_unit
#print axioms AnchorRates.level_tangent_unit
#print axioms AnchorRates.level_independent
#print axioms AnchorRates.level_read_independent
#print axioms AnchorRates.level_tangent_independent
