import AcoBase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I K S L : Type} [Fintype I] [Fintype K] [Fintype S]
    [DecidableEq I] [DecidableEq K] [DecidableEq L]

def route (x y : I) (π : Equiv.Perm K) (tag : K → L) (l : L) (p : ℝ) (rt : ℝ → ℝ := Real.sqrt) :
    Sq (I × K) := Matrix.of fun i j =>
  if i.1 = y ∧ tag i.2 = l ∧ (x,π i.2) = j then ((rt p : ℝ) : ℂ) else 0

theorem route_gram (x y : I) (π : Equiv.Perm K) (tag : K → L) (l : L) (p : ℝ)
    (hp : 0 ≤ p) (i j : I × K) :
    ((route x y π tag l p)ᴴ * route x y π tag l p) i j =
    if i = j ∧ x = i.1 ∧ tag (π.symm i.2) = l then (p:ℂ) else 0 := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (y,π.symm i.2) (mem_univ _)]
  · rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    simp only [conjTranspose_apply,route,of_apply,Equiv.apply_symm_apply,Prod.mk.injEq,
      true_and, and_true]
    split_ifs <;> simp_all [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hp]
    grind
  · rintro ⟨a,b⟩ _ ne
    rw [conjTranspose_apply]
    have h : (route x y π tag l p) (a,b) i = 0 := by
      rw [route,of_apply,ite_eq_right]
      rintro ⟨e,_,g⟩
      subst i
      exact ne (Prod.ext e (π.symm_apply_apply b).symm)
    rw [h,star_zero,zero_mul]

theorem route_value (x y : I) (π : Equiv.Perm K) (tag : K → L) (l : L) (p : ℝ)
    (hp : 0 ≤ p) (A : Sq (I × K)) (i j : I × K) :
    (route x y π tag l p * A * (route x y π tag l p)ᴴ) i j =
      if i.1 = y ∧ j.1 = y ∧ tag i.2 = l ∧ tag j.2 = l then
        (p:ℂ) * A (x,π i.2) (x,π j.2) else 0 := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (x,π j.2) (mem_univ _)]
  · rw [Matrix.mul_apply,sum_eq_single_of_mem (x,π i.2) (mem_univ _)]
    · simp only [route,of_apply,conjTranspose_apply,and_true]
      have a : ((Real.sqrt p : ℝ) : ℂ)^2 = (p : ℂ) := by
        rw [← Complex.ofReal_pow,Real.sq_sqrt hp]
      split_ifs <;> simp_all
      grind
    · intro k _ h
      simp [route,h.symm]
  · intro k _ h
    simp [conjTranspose_apply,route,h.symm]

end ArithmeticCriticalObstruction

