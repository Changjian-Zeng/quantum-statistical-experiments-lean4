import JointTransport
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Abel

noncomputable section
namespace JointPowers
open Matrix NormedSpace JointOrdered JointTransport
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def left (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Sq I →ₐ[ℂ] Sq (I × J) where
  toFun A := A ⊗ₖ (1 : Sq J)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_kronecker, one_kronecker_one]

def right (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Sq J →ₐ[ℂ] Sq (I × J) where
  toFun A := (1 : Sq I) ⊗ₖ A
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    kronecker_smul, one_kronecker_one]

theorem cross (A : Sq I) (B : Sq J) :
    left I J A * right I J B = A ⊗ₖ B ∧ right I J B * left I J A = A ⊗ₖ B := by
  change (A ⊗ₖ (1 : Sq J)) * ((1 : Sq I) ⊗ₖ B) = A ⊗ₖ B ∧
    ((1 : Sq I) ⊗ₖ B) * (A ⊗ₖ (1 : Sq J)) = A ⊗ₖ B
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, and_self]

def splitSum (A : Sq I) (B : Sq J) := left I J A + right I J B

theorem split_add (A C : Sq I) (B D : Sq J) :
    splitSum (A + C) (B + D) = splitSum A B + splitSum C D := by
  simp only [splitSum, map_add]
  abel

theorem split_smul (c : ℂ) (A : Sq I) (B : Sq J) :
    splitSum (c • A) (c • B) = c • splitSum A B := by
  simp only [splitSum, map_smul, smul_add]

theorem split_star (A : Sq I) (B : Sq J) :
    splitSum Aᴴ Bᴴ = (splitSum A B)ᴴ := by
  change Aᴴ ⊗ₖ (1 : Sq J) + (1 : Sq I) ⊗ₖ Bᴴ =
    (A ⊗ₖ (1 : Sq J) + (1 : Sq I) ⊗ₖ B)ᴴ
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one]

theorem split_bracket (A C : Sq I) (B D : Sq J) :
    splitSum (A * C - C * A) (B * D - D * B) =
      splitSum A B * splitSum C D - splitSum C D * splitSum A B := by
  simp only [splitSum, map_sub, map_mul, Matrix.mul_add, Matrix.add_mul,
    (cross A D).1, (cross A D).2, (cross C B).1, (cross C B).2]
  abel

open scoped Matrix.Norms.Operator in
theorem exp_hom (h : Sq I →ₐ[ℂ] Sq J) (A : Sq I) :
    exp (h A) = h (exp A) :=
  (NormedSpace.map_exp h h.toLinearMap.continuous_of_finiteDimensional A).symm

theorem split_exp (A : Sq I) (B : Sq J) :
    exp (splitSum A B) = exp A ⊗ₖ exp B := by
  have hc : Commute (left I J A) (right I J B) := (cross A B).1.trans (cross A B).2.symm
  rw [splitSum, Matrix.exp_add_of_commute _ _ hc, exp_hom, exp_hom, (cross _ _).1]

def join (I : Type) (n : ℕ) [Fintype I] [DecidableEq I] :
    Sq (I × (Fin n → I)) ≃⋆ₐ[ℂ] Sq (Fin (n + 1) → I) :=
  Matrix.reindexStarAlgEquiv ℂ ℂ (Fin.consEquiv fun _ : Fin (n + 1) => I)

def liftSum (A : Sq I) : (n : ℕ) → Sq (Fin n → I)
  | 0 => 0
  | n + 1 => join I n (splitSum A (liftSum A n))

theorem lift_add (A B : Sq I) (n : ℕ) :
    liftSum (A + B) n = liftSum A n + liftSum B n := by
  induction n with
  | zero => simp [liftSum]
  | succ n ih => rw [liftSum, ih, split_add, map_add, liftSum, liftSum]

theorem lift_smul (A : Sq I) (n : ℕ) (c : ℂ) :
    liftSum (c • A) n = c • liftSum A n := by
  induction n with
  | zero => simp [liftSum]
  | succ n ih => rw [liftSum, ih, split_smul, map_smul, liftSum]

theorem lift_real (A : Sq I) (n : ℕ) (t : ℝ) :
    liftSum (t • A) n = t • liftSum A n := by
  simpa only [Complex.coe_smul] using lift_smul A n (t : ℂ)

theorem lift_star (A : Sq I) (n : ℕ) : liftSum Aᴴ n = (liftSum A n)ᴴ := by
  induction n with
  | zero => simp [liftSum]
  | succ n ih =>
    rw [liftSum, ih, split_star, liftSum, ← star_eq_conjTranspose, map_star,
      star_eq_conjTranspose]

theorem lift_hermitian {A : Sq I} (ha : A.IsHermitian) (n : ℕ) :
    (liftSum A n).IsHermitian := by
  rw [Matrix.IsHermitian, ← lift_star, ha.eq]

theorem lift_bracket (A B : Sq I) (n : ℕ) :
    liftSum (A * B - B * A) n =
      liftSum A n * liftSum B n - liftSum B n * liftSum A n := by
  induction n with
  | zero => simp [liftSum]
  | succ n ih =>
    rw [liftSum, ih, split_bracket, map_sub, map_mul, map_mul, liftSum, liftSum]

theorem lift_commute {A B : Sq I} (h : Commute A B) (n : ℕ) :
    Commute (liftSum A n) (liftSum B n) := by
  have z : liftSum (0 : Sq I) n = 0 := by
    simpa using lift_smul A n 0
  apply sub_eq_zero.mp
  rw [← lift_bracket, h.eq, sub_self, z]

end JointPowers