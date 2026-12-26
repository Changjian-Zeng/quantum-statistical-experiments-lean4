import ExponentialPairs

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  {A B : Mat H} {d n : ℕ} {P Q : Mat (Fin d)}

theorem diagonal_transform {x : H → ℝ} (f : ℝ → ℂ)
    (h : Commute (diagonal (fun j => (x j : ℂ))) B) :
    Commute (diagonal (fun j => f (x j))) B := by
  have ht := h.eq
  change _ * B = B * _
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases hz : B i j = 0
  · simp [hz]
  have e := congrArg (fun T : Mat H => T i j) ht
  simp only [diagonal_mul,mul_diagonal] at e
  rw [mul_comm (B i j)] at e
  have he : x i = x j := Complex.ofReal_injective (mul_right_cancel₀ hz e)
  rw [he,mul_comm]

theorem functional_commute (ha : A.IsHermitian) (h : Commute A B) (f : ℝ → ℂ) :
    Commute (ha.eigenvectorUnitary.val *
      diagonal (fun j => f (ha.eigenvalues j)) * ha.eigenvectorUnitary.valᴴ) B := by
  let U := ha.eigenvectorUnitary.val
  let D := diagonal (fun j => (ha.eigenvalues j : ℂ))
  let E := diagonal (fun j => f (ha.eigenvalues j))
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hd : Uᴴ * A = D * Uᴴ := by
    have hs : A = U * D * Uᴴ := ha.spectral_theorem
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have he : A * U = U * D := sep_basis ha
  have hb : Commute D (Uᴴ * B * U) := by
    change D * (Uᴴ * B * U) = Uᴴ * B * U * D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hd,Matrix.mul_assoc Uᴴ A B,h.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ * B) A,he,Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have hh : Commute E (Uᴴ * B * U) := diagonal_transform f hb
  have hs := congrArg (fun T : Mat H => U * T * Uᴴ) hh.eq
  change U * E * Uᴴ * B = B * (U * E * Uᴴ)
  simp only [Matrix.mul_assoc] at hs
  rw [hv,Matrix.mul_one,← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul] at hs
  simpa only [Matrix.mul_assoc] using hs

theorem positive_power_commute (hp : P.IsHermitian) (h : Commute P Q) (s : ℝ) :
    Commute (ZeroInterDuality.matPosRpow P s) Q := by
  rw [ZeroInterDuality.matPosRpow,dite_eq_left hp]
  exact functional_commute hp h (fun x => ((if 0 < x then x^s else 0 : ℝ) : ℂ))

variable {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

set_option maxRecDepth 6000 in
theorem retained_commute_one (t : ℝ) (i : I) (h : Commute (X i) Q) :
    Commute (retainedProjector hx w t i) Q := by
  rw [retained_form]
  unfold rowBasis rowLevels
  have z := functional_commute (hx i).1.isHermitian h
    (fun x => if t ≤ w i * x then (1:ℂ) else 0)
  exact z

theorem retained_commute_pair (t : ℝ) {i j : I} (h : Commute (X i) (X j)) :
    Commute (retainedProjector hx w t i) (retainedProjector hx w t j) :=
  (retained_commute_one hx w t j (retained_commute_one hx w t i h).symm).symm

end MultipleDecisions
