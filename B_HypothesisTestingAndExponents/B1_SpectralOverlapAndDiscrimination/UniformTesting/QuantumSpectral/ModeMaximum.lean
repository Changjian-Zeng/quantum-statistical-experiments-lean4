import QuantumSpectral.ModeCount

noncomputable section
namespace QuantumSpectral
open Finset

private theorem point_mode (p q : ℕ) :
    q.factorial * q ^ p ≤ p.factorial * q ^ q := by
  rcases le_total p q with hp | hq
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [← Nat.factorial_mul_ascFactorial, pow_add, mul_comm ((p + k) ^ p), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add p k))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [← Nat.factorial_mul_ascFactorial, pow_add, mul_comm (q ^ q), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Nat.pow_succ_le_ascFactorial q k).trans (Nat.ascFactorial_le k (Nat.le_succ q))))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The empirical count vector maximizes the unnormalized multinomial weight. -/
theorem empirical_maximum (p q : ι → Fin (n+1)) (h : 0 < multiplicity n q) :
    multiplicity n p * (∏ i, (q i).val ^ (p i).val) ≤
    multiplicity n q * (∏ i, (q i).val ^ (q i).val) := by
  by_cases hp : 0 < multiplicity n p
  · have pos : 0 < ∏ i, (q i).val.factorial :=
      prod_pos fun _ _ => Nat.factorial_pos _
    have bound :
        (∏ i, (q i).val.factorial) * (∏ i, (q i).val ^ (p i).val) ≤
        (∏ i, (p i).val.factorial) * (∏ i, (q i).val ^ (q i).val) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_le_prod fun i _ => point_mode _ _
    apply le_of_mul_le_mul_left _ pos
    rw [mul_left_comm, ← mul_assoc _ (multiplicity n q), mul_comm _ (multiplicity n q),
      mode_factorial q h, ← mode_factorial p hp, mul_assoc (multiplicity n p) (∏ i, (p i).val.factorial)]
    exact Nat.mul_le_mul_left _ bound
  · simp [Nat.eq_zero_of_not_pos hp]

theorem empirical_bound (q : ι → Fin (n+1)) (h : 0 < multiplicity n q) :
    n ^ n ≤ (n + 1) ^ Fintype.card ι * multiplicity n q * (∏ i, (q i).val ^ (q i).val) := by
  have ht : (∑ i, (q i).val) = n := by
    obtain ⟨w, rfl⟩ := mode_witness h
    exact tag_total w
  let f := fun p : ι → Fin (n+1) => ∏ i, (q i).val ^ (p i).val
  have hw (w : Fin n → ι) : (∏ j, (q (w j)).val) = f (tagOf w) := by
    rw [← prod_fiberwise' univ w (fun i => (q i).val)]
    simp only [prod_const]
    rfl
  calc
    _ = ∏ _j : Fin n, ∑ i, (q i).val := by simp [ht]
    _ = ∑ w : Fin n → ι, f (tagOf w) := by
      rw [Fintype.prod_sum (fun (_ : Fin n) (i : ι) => (q i).val)]
      exact sum_congr rfl fun w _ => hw w
    _ = ∑ p, multiplicity n p * f p := by
      rw [← sum_fiberwise' univ (@tagOf ι _ n) f]
      simp only [sum_const, smul_eq_mul, multiplicity]
    _ ≤ ∑ _p : ι → Fin (n+1), multiplicity n q * f q :=
      sum_le_sum fun p _ => empirical_maximum p q h
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, ← mul_assoc]

end QuantumSpectral
