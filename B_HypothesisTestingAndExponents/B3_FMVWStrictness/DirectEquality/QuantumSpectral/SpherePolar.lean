import QuantumSpectral.OrbitFlat
import Mathlib.Algebra.Polynomial.Roots
import ZeroInterDuality.SymmetricCompression

/-! Polarization by extending a polynomial identity on a real line. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality

variable {m n : ℕ}

/-- Vary the two arguments with conjugate parameters. After taking the star
in the first slot, the expression is a polynomial in the second parameter. -/
private theorem polar_line {P : Mat (Fin (m^n) × Fin (m^n))}
    (hd : ∀ X : Space m, star (flat (matTensorPow X n)) ⬝ᵥ P *ᵥ flat (matTensorPow X n) = 0)
    (A B : Space m) (w : ℂ) :
    star (flat (matTensorPow (A + star w • B) n)) ⬝ᵥ
      P *ᵥ flat (matTensorPow (A + w • B) n) = 0 := by
  let e := tupleEquivPow m n
  let q (A B : Space m) (i : Fin (m^n) × Fin (m^n)) :=
    ∏ t : Fin n, (Polynomial.C (A (e i.1 t) (e i.2 t)) +
      Polynomial.X * Polynomial.C (B (e i.1 t) (e i.2 t)))
  let L := q (A.map star) (B.map star)
  let R := q A B
  let f (z : ℂ) := flat (matTensorPow (A + z • B) n)
  have entry (z : ℂ) (i : Fin (m^n) × Fin (m^n)) :
      f z i = ∏ t, (A (e i.1 t) (e i.2 t) + z * B (e i.1 t) (e i.2 t)) := by
    have a := matTensorPow_apply_tuple (A + z • B) n (e i.1) (e i.2)
    dsimp [e] at a
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at a
    exact a
  have left (z : ℂ) (i) : (L i).eval z = star (f (star z) i) := by
    rw [entry, star_prod]
    simp only [L, q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Matrix.map_apply, star_add, star_mul, star_star]
    exact Finset.prod_congr rfl fun t _ => congrArg (_ + ·) (mul_comm _ _)
  have right (z : ℂ) (i) : (R i).eval z = f z i := by
    rw [entry]
    simp only [R, q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  let H := ∑ i, L i * ∑ j, Polynomial.C (P i j) * R j
  have he (z : ℂ) : H.eval z = star (f (star z)) ⬝ᵥ P *ᵥ f z := by
    simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      left, right, dotProduct, mulVec, Pi.star_apply]
  have hs : (range Complex.ofReal).Infinite :=
    (infinite_range_iff Complex.ofReal_injective).mpr inferInstance
  have hz : H = 0 := by
    apply H.eq_zero_of_infinite_isRoot (hs.mono _)
    rintro _ ⟨r, rfl⟩
    change H.eval (r : ℂ) = 0
    rw [he, Complex.star_def, Complex.conj_ofReal]
    exact hd _
  exact (he w).symm.trans (by rw [hz, Polynomial.eval_zero])

theorem sphere_polar {P : Mat (Fin (m^n) × Fin (m^n))}
    (hd : ∀ X : Space m, star (flat (matTensorPow X n)) ⬝ᵥ P *ᵥ flat (matTensorPow X n) = 0)
    (X Y : Space m) :
    star (flat (matTensorPow X n)) ⬝ᵥ P *ᵥ flat (matTensorPow Y n) = 0 := by
  let A := (1/2 : ℂ) • (X + Y)
  let B := (Complex.I / 2) • (X - Y)
  have l : A + star Complex.I • B = X := by
    unfold A B
    rw [Complex.star_def, Complex.conj_I, smul_smul, ← mul_div_assoc, neg_mul, Complex.I_mul_I]
    module
  have r : A + Complex.I • B = Y := by
    unfold A B
    rw [smul_smul, ← mul_div_assoc, Complex.I_mul_I]
    module
  simpa only [l, r] using polar_line hd A B Complex.I

end QuantumSpectral
