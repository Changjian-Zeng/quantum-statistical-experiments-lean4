import PowerReading

noncomputable section
namespace SingleSign
open Polynomial
set_option maxHeartbeats 1800000

def NewtonData (E : Polynomial ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (↑n + 1 : ℂ) * E.coeff (n+1) =
    ∑ k ∈ Finset.range (n+1), (-1:ℂ)^k * c (k+1) * E.coeff (n-k)

theorem NewtonData.unique {E : Polynomial ℂ} {c d : ℕ → ℂ}
    (h : NewtonData E c) (g : NewtonData E d) (he : E.coeff 0 = 1) (n : ℕ) :
    c (n+1) = d (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := (h n).symm.trans (g n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, he, mul_one, mul_one] at e
    have low :
        (∑ k ∈ Finset.range n, (-1:ℂ)^k * c (k+1) * E.coeff (n-k)) =
        ∑ k ∈ Finset.range n, (-1:ℂ)^k * d (k+1) * E.coeff (n-k) := by
      exact Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [low] at e
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℂ) ≠ 0)) (add_left_cancel e)

/-- Coefficient contribution of a single differentiated linear factor. -/
theorem newton_factor {P Q : Polynomial ℂ} {z : ℂ}
    (eq : Q * (1 + C z * X) = P) (n : ℕ) :
    (Q * C z).coeff n =
      ∑ k ∈ Finset.range (n+1), (-1:ℂ)^k * z^(k+1) * P.coeff (n-k) := by
  induction n with
  | zero =>
    rw [← eq, mul_add, mul_one, ← mul_assoc]
    simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul,
      Nat.sub_zero, coeff_add, coeff_mul_X_zero, add_zero, coeff_mul_C]
    exact mul_comm _ _
  | succ n ih =>
    have top : P.coeff (n+1) = Q.coeff (n+1) + (Q * C z).coeff n := by
      rw [← eq, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X]
    have step (k : ℕ) :
        (-1:ℂ)^(k+1) * z^(k+1+1) * P.coeff (n+1-(k+1)) =
          (-z) * ((-1:ℂ)^k * z^(k+1) * P.coeff (n-k)) := by
      rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1:ℂ) k, pow_succ z (k+1)]
      ring
    rw [Finset.sum_range_succ']
    simp only [step, ← Finset.mul_sum, ← ih, Nat.sub_zero, pow_zero, zero_add, pow_one,
      one_mul, top, coeff_mul_C]
    ring

theorem newton_product {D : Type} [Fintype D] (z : D → ℂ) :
    NewtonData (∏ i, (1 + C (z i) * X)) (fun n => ∑ i, z i ^ n) := by
  classical
  intro n
  rw [mul_comm, ← coeff_derivative, derivative_prod_finset, finsetSum_coeff]
  simp only [derivative_add, derivative_one, derivative_C_mul, derivative_X, mul_one,
    zero_add, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact newton_factor (Finset.prod_erase_mul Finset.univ (fun j => 1 + C (z j) * X) hi) n

theorem newton_constant {D : Type} [Fintype D] (z : D → ℂ) :
    (∏ i, (1 + C (z i) * X)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

end SingleSign
#print axioms SingleSign.NewtonData
#print axioms SingleSign.NewtonData.unique
#print axioms SingleSign.newton_factor
#print axioms SingleSign.newton_product
#print axioms SingleSign.newton_constant
