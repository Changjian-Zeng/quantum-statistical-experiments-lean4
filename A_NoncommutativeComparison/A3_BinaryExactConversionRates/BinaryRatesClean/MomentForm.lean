import FactorList
import NewtonData
import RootTest
import CycleBound

noncomputable section
namespace SingleSign
open Polynomial Matrix QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {d : ℕ} {c : ℕ → ℂ} {E : Polynomial ℂ} {D : Type} [Fintype D]

theorem poly_value (p : Polynomial ℂ) (z : ℂ) :
    p.eval z = ∑ i : Fin (p.natDegree+1), p.coeff i.val * z ^ i.val := by
  rw [eval_eq_sum_range, Finset.sum_range]

theorem moment_form (z : D → ℂ) (p : Polynomial ℂ)
    (h : ∀ n : ℕ, c (n+1) = ∑ k, z k ^ (n+1)) :
    let a := fun i : Fin (p.natDegree+1) => p.coeff i.val
    let M := Matrix.of (fun i j : Fin (p.natDegree+1) => c (i.val+j.val+1))
    (∑ k, z k * star (p.eval (star (z k))) * p.eval (z k)) = star a ⬝ᵥ M *ᵥ a := by
  intro a M
  simp only [a,M,dotProduct,mulVec,of_apply,Pi.star_apply,h,poly_value,star_sum,
    star_mul',star_pow,star_star,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ,pow_add]
  ring

theorem positive_factors (he : E.coeff 0 = 1) (rec : NewtonData E c)
    (hp : ∀ d : ℕ, (Matrix.of (fun i j : Fin d => c (i.val+j.val+1))).PosSemidef) :
    ∃ x : Fin E.natDegree → ℝ, (∀ i, 0 < x i) ∧
      E = (∏ i, (1 + C (x i : ℂ) * X)) ∧
      ∀ n : ℕ, c (n+1) = ∑ i, (x i : ℂ)^(n+1) := by
  obtain ⟨z,nz,fact⟩ := normalized_factors E he
  have rec' : NewtonData E (fun n => ∑ i, z i ^ n) := by
    exact Eq.mp (congrArg (fun P => NewtonData P (fun n => ∑ i, z i ^ n)) fact.symm) (newton_product z)
  have h : ∀ n : ℕ, c (n+1) = ∑ i, z i ^ (n+1) := rec.unique rec' he
  have pos (p : Polynomial ℂ) : 0 ≤ (∑ i, z i * star (p.eval (star (z i))) * p.eval (z i)).re := by
    rw [moment_form z p h]
    exact (Complex.nonneg_iff.mp ((hp _).dotProduct_mulVec_nonneg _)).1
  choose x hx eq using parameters_pos nz pos
  simp only [eq] at fact h
  exact ⟨x,hx,fact,h⟩

end SingleSign
#print axioms SingleSign.poly_value
#print axioms SingleSign.moment_form
#print axioms SingleSign.positive_factors
