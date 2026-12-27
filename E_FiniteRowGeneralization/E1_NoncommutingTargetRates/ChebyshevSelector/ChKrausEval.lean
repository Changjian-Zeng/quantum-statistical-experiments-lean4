import ChKrausSpan

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

open Polynomial

theorem occup_pow_mul (hp : P * P = P) (A : Finset D) (n : ℕ) :
    (OccupCount D P)^n * Occup P A = (A.card:ℂ)^n • Occup P A := by
  induction n with
  | zero => simp only [pow_zero,Matrix.one_mul,one_smul]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,occup_count_mul hp,Matrix.mul_smul,ih,
      smul_smul,pow_succ',mul_comm]

theorem occup_aeval_mul (hp : P * P = P) (A : Finset D) (z : ℝ[X]) :
    (aeval (OccupCount D P) z) * Occup P A =
      (Complex.ofReal (z.eval (A.card:ℝ))) • Occup P A := by
  induction z using Polynomial.induction_on' with
  | add u v hu hv =>
    rw [map_add,Matrix.add_mul,hu,hv,eval_add,Complex.ofReal_add,add_smul]
  | monomial n c =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.smul_mul,occup_pow_mul hp,eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,← Complex.coe_smul,smul_smul]

theorem occup_effect (hp : P * P = P) (S : Finset D) (z : ℝ[X]) :
    OccupQ P S * (aeval (OccupCount D P) z) =
      OccupSum P (fun A => if S ⊆ A then z.eval (A.card:ℝ) else 0) := by
  refine occup_ext P fun A => ?_
  rw [Matrix.mul_assoc,occup_aeval_mul hp,Matrix.mul_smul,occup_q_mul hp,occup_sum_mul hp]
  by_cases h : S ⊆ A <;> simp [h]

theorem occup_square_sum (hp : P * P = P) (ha : Pᴴ = P)
    (S : Finset D) (z : ℝ[X]) {N : ℕ} (r : Fin N → Finset D → ℝ)
    (hr : ∀ A, ∑ i, (r i A)^2 = if S ⊆ A then z.eval (A.card:ℝ) else 0) :
    (∑ i, (OccupSum P (r i))ᴴ * OccupSum P (r i)) = OccupQ P S * aeval (OccupCount D P) z := by
  rw [occup_effect hp]
  simp only [occup_sum_star ha,occup_sum_prod hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_smul,← Complex.ofReal_sum,← hr]
  simp only [sq]

theorem occup_q_fix (hp : P * P = P) (S : Finset D) (f : Finset D → ℝ)
    (hf : ∀ A, ¬ S ⊆ A → f A = 0) :
    OccupQ P S * OccupSum P f = OccupSum P f ∧
    OccupSum P f * OccupQ P S = OccupSum P f := by
  rw [occup_q_span hp,occup_sum_prod hp,occup_sum_prod hp]
  constructor <;> congr 1 <;> ext A <;> by_cases h : S ⊆ A
  · simp [h]
  · simp [h,hf A h]
  · simp [h]
  · simp [h,hf A h]

end ChebyshevSelector
