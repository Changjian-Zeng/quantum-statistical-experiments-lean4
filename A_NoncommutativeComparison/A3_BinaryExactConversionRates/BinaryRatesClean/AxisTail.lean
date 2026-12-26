import FieldOps

noncomputable section
namespace SphereCalculus
open CircleLimits SphereMoments CongruentForms MeasureTheory Matrix

theorem size_factorial (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    sizeAt D n * ((Fintype.card D - 1).factorial : ℝ) * n.factorial =
      ((n + Fintype.card D - 1).factorial : ℝ) := by
  let a : Fin n → D := fun _ => Classical.arbitrary D
  have t : wordType a ∈ typeSet D n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have m : (CongruentForms.multiplicity n (wordType a) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiplicity_pos t).ne'
  have f : (CongruentForms.multiplicity n (wordType a) : ℂ) *
      (∏ i, ((wordType a i).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast RayForms.multiplicity_factorial (D := D) (n := n) ⟨_,t⟩
  have q : wordPair a a = powerPair (wordType a) (wordType a) := by
    funext z
    rw [wordPair, wordVector, word_prod, powerPair]
  have d : ((n + Fintype.card D - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have g := gaussian_frame a a
  rw [q, power_moment _ _ rfl, ite_eq_left rfl, word_type_sum, frame_entry,
    ite_eq_left rfl, ← mul_div_assoc, div_eq_iff d] at g
  apply Complex.ofReal_injective
  push_cast
  rw [← f, mul_comm (CongruentForms.multiplicity _ _ : ℂ), ← mul_assoc,
    mul_assoc (sizeAt D n : ℂ), g, mul_comm _ (CongruentForms.multiplicity _ _ : ℂ),
    ← mul_assoc, mul_inv_cancel₀ m, one_mul]

theorem size_step (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    ((n : ℝ) + 1) * sizeAt D (n+1) = ((n : ℝ) + Fintype.card D) * sizeAt D n := by
  have s := size_factorial D (n+1)
  have u : 0 < Fintype.card D := Fintype.card_pos
  have e : n + 1 + Fintype.card D - 1 = n + Fintype.card D - 1 + 1 := by omega
  rw [e, Nat.factorial_succ, Nat.factorial_succ,
    show n + Fintype.card D - 1 + 1 = n + Fintype.card D by omega] at s
  push_cast at s
  rw [← size_factorial D n] at s
  have p : ((Fintype.card D - 1).factorial : ℝ) * n.factorial ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  apply mul_right_cancel₀ p
  linear_combination s

theorem tail_mass {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {x : D → ℂ} (u : star x ⬝ᵥ x = 1) {n : ℕ} (h : 0 < n) :
    ((n : ℝ) + 1) * sizeAt D (n+1) *
      (∫ z, axisCoord x z ^ n * (1 - axisCoord x z) ∂directions D) = (Fintype.card D : ℝ) - 1 := by
  have e (z : D → ℂ) : axisCoord x z ^ n * (1 - axisCoord x z) =
      axisCoord x z ^ n - axisCoord x z ^ (n+1) := by rw [mul_sub, mul_one, pow_succ]
  simp_rw [e]
  rw [integral_sub (average_int x n) (average_int x (n+1)), mul_sub, size_step,
    mul_assoc, average_mass u h, mul_one, ← size_step, mul_assoc, average_mass u (Nat.succ_pos n)]
  ring

end SphereCalculus

#print axioms SphereCalculus.size_factorial
#print axioms SphereCalculus.size_step
#print axioms SphereCalculus.tail_mass
