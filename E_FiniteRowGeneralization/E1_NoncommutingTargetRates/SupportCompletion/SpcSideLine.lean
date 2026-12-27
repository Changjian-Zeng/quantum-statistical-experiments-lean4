import CentralTargetRates

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {J B T : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

def sidePower (x : J → ℂ) (m : ℕ) (u : Fin m → J) : ℂ := ∏ j, x (u j)

omit [DecidableEq J] in
theorem side_inner (x y : J → ℂ) (m : ℕ) :
    star (sidePower x m) ⬝ᵥ sidePower y m = (star x ⬝ᵥ y)^m := by
  calc
    _ = ∏ _j : Fin m, ∑ i, star (x i) * y i := by
      rw [Fintype.prod_sum (κ := fun _ : Fin m => J)]
      simp only [dotProduct,sidePower,Pi.star_apply,star_prod,prod_mul_distrib]
    _ = _ := by simp [dotProduct]

omit [DecidableEq J] in
theorem side_power_fix (P : Sq J) (x : J → ℂ) (h : P *ᵥ x = x) (m : ℕ) :
    Tens m P *ᵥ sidePower x m = sidePower x m := by
  have h' : Tens m P *ᵥ sidePower x m = sidePower (P *ᵥ x) m := by
    funext u
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,sidePower,Fintype.prod_sum,prod_mul_distrib]
  rwa [h] at h'

def sideLine (x : J → ℂ) (U : Sq B) (a : B) : Matrix J B ℂ :=
  Matrix.of fun j k => x j * U a k

omit [DecidableEq J] [DecidableEq B] in
theorem side_line_cross (x y : J → ℂ) (U V : Sq B) :
    ∑ a, (sideLine x U a)ᴴ * sideLine y V a = (star x ⬝ᵥ y) • (Uᴴ * V) := by
  ext i k
  simp only [sideLine,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Matrix.of_apply,star_mul,Matrix.smul_apply,smul_eq_mul,dotProduct,Pi.star_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq J] [DecidableEq B] in
theorem side_line_fix (E : Sq J) (x : J → ℂ) (U Z : Sq B)
    (h : U * Z = 0 ∨ E *ᵥ x = x) (a : B) :
    E * (sideLine x U a * Z) = sideLine x U a * Z := by
  have he : sideLine x U a * Z = sideLine x (U * Z) a := by
    ext i k
    simp only [sideLine,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum,mul_assoc]
  rw [he]
  rcases h with h|h
  · rw [h]
    have hz : sideLine x (0 : Sq B) a = 0 := by ext; simp [sideLine]
    rw [hz,Matrix.mul_zero]
  have hh : E * sideLine x (U * Z) a = sideLine (E *ᵥ x) (U * Z) a := by
    ext i k
    simp only [sideLine,Matrix.mul_apply,Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  rw [hh,h]

theorem side_realize (K : B → Matrix J B ℂ) (E : T → Sq J) (Z : T → Sq B)
    (h : ∀ a i, E i * (K a * Z i) = K a * Z i) :
    ∃ P : CPMap B J, P.krausSum = ∑ a, (K a)ᴴ * K a ∧
      ∀ i, E i * P.apply (Z i) = P.apply (Z i) := by
  let e := Fintype.equivFin B
  refine ⟨⟨_,fun a => K (e.symm a)⟩,?_,?_⟩
  · unfold CPMap.krausSum
    dsimp only
    rw [← e.sum_comp]
    simp
  intro i
  simp only [CPMap.apply,Matrix.mul_sum,← Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_assoc (E i) (K _) (Z i),h]

end SupportCompletion
