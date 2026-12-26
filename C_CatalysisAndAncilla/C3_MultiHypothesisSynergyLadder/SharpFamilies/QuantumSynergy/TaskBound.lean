import QuantumSynergy.BasisProb

/-! A common input atom limits every exact conversion of the diagonal
task. At a fixed output coordinate, its contribution is bounded by every
row, so multiplying over the hypotheses gives a uniform bound. -/
noncomputable section
namespace QuantumSynergy
open Matrix CatalystCenterPetz

variable {h : ℕ} (q : ℕ)

private theorem prod_mono (S : Finset (Fin h)) {f g : Fin h → ℝ}
    (nn : ∀ i ∈ S, 0 ≤ f i) (le : ∀ i ∈ S, f i ≤ g i) :
    (∏ i ∈ S, f i) ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have pos (j) (hj : j ∈ S) := nn j (Finset.mem_insert_of_mem hj)
    have cmp (j) (hj : j ∈ S) := le j (Finset.mem_insert_of_mem hj)
    exact mul_le_mul (le i (Finset.mem_insert_self i S)) (ih pos cmp)
      (Finset.prod_nonneg pos) ((nn i (Finset.mem_insert_self i S)).trans (le i (Finset.mem_insert_self i S)))

private def commonIndex (h : ℕ) : (n : ℕ) → Fin ((h + 1) ^ n)
  | 0 => 0
  | n + 1 => finProdFinEquiv (commonIndex h n, 0)

private theorem common_mass (i : Fin h) :
    ∀ n, lawPower (inputLaw q i) n (commonIndex h n) = common q h ^ n
  | 0 => by simp [lawPower]
  | n + 1 => by
    simp only [commonIndex, lawPower, Equiv.symm_apply_apply, common_mass i n, pow_succ]
    simp [inputLaw]

private theorem column_product (hl : large q h ≤ 1)
    (op : ∀ i y : Fin h, 0 < outputLaw q i y) (y : Fin h) :
    (∏ i, outputLaw q i y) ≤ small q h := by
  calc
    _ ≤ ∏ i : Fin h, if y = i then small q h else 1 := by
      refine prod_mono _ (fun i _ => (op i y).le) fun i _ => ?_
      unfold outputLaw
      split <;> first | exact le_rfl | exact hl
    _ = _ := by simp

private theorem output_product (hl : large q h ≤ 1)
    (op : ∀ i y : Fin h, 0 < outputLaw q i y) :
    ∀ (m : ℕ) (z : Fin (h ^ m)), (∏ i, lawPower (outputLaw q i) m z) ≤ small q h ^ m
  | 0, _ => by simp [lawPower]
  | m + 1, z => by
    simp only [lawPower, Finset.prod_mul_distrib, pow_succ]
    exact mul_le_mul (output_product hl op m _) (column_product q hl op _)
      (Finset.prod_nonneg fun i _ => (op i _).le)
      (pow_nonneg (by unfold small; positivity) _)

private theorem point_bound (hh : 3 ≤ h) (hl : large q h ≤ 1)
    (op : ∀ i y : Fin h, 0 < outputLaw q i y) (m : ℕ) (z : Fin (h ^ m))
    (b : ℝ) (hb : 0 ≤ b) (dom : ∀ i : Fin h, b ≤ lawPower (outputLaw q i) m z) :
    b ≤ (1 / (h : ℝ)) ^ ((q+4)*m) := by
  have ub : b ^ h ≤ ((1 / (h : ℝ)) ^ ((q+4)*m)) ^ h := by
    calc
      _ = ∏ _i : Fin h, b := by simp
      _ ≤ ∏ i, lawPower (outputLaw q i) m z :=
        prod_mono _ (fun _ _ => hb) (fun i _ => dom i)
      _ ≤ small q h ^ m := output_product q hl op m z
      _ = _ := by
        unfold small
        rw [← pow_mul, ← pow_mul, Nat.mul_right_comm (q+4) h m]
  by_contra! bad
  exact (pow_lt_pow_left₀ bad (by positivity) (by omega : h ≠ 0)).not_ge ub

theorem task_bound {h : ℕ} (hh : 3 ≤ h) (hs : 1/(h:ℝ) ≤ common q h) (hl : large q h ≤ 1)
    (ip : ∀ i : Fin h, ∀ x, 0 < inputLaw q i x) (op : ∀ i y : Fin h, 0 < outputLaw q i y)
    {n m : ℕ} (hn : 0 < n)
    (hc : ExactConvertible (expTensorPow (sourceAt q h) n) (expTensorPow (targetAt q h) m)) :
    (q+3)*m ≤ n := by
  by_cases hm : m = 0
  · rw [hm, mul_zero]; exact hn.le
  obtain ⟨Φ, act⟩ := hc
  have gt : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hp : (0 : ℝ) < h := by linarith
  have hc0 : 0 ≤ common q h := le_trans (by positivity) hs
  have dom (i : Fin h) (z : Fin (h ^ m)) :
      common q h ^ n * basisProb Φ (commonIndex h n) z ≤ lawPower (outputLaw q i) m z := by
    have eq := congrArg (fun M : Matrix (Fin (h ^ m)) (Fin (h ^ m)) ℂ => (M z z).re) (act i)
    simp only [expTensorPow, sourceAt, targetAt, lawPower_eq, basisProb_action,
      Matrix.diagonal_apply_eq, Complex.ofReal_re] at eq
    rw [← eq, ← common_mass q i n]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (lawPower_nonneg _ (ip i) n j) (basisProb_nonneg Φ j z))
      (Finset.mem_univ _)
  have ub : (1 / (h : ℝ)) ^ n ≤ (1 / (h : ℝ)) ^ ((q+3)*m) := by
    calc
      _ ≤ common q h ^ n := pow_le_pow_left₀ (by positivity) hs n
      _ = ∑ z, common q h ^ n * basisProb Φ (commonIndex h n) z := by
        rw [← Finset.mul_sum, basisProb_sum, mul_one]
      _ ≤ ∑ _z : Fin (h ^ m), (1 / (h : ℝ)) ^ ((q+4)*m) :=
        Finset.sum_le_sum fun z _ => point_bound q hh hl op m z _
          (mul_nonneg (pow_nonneg hc0 n) (basisProb_nonneg Φ _ z)) (fun i => dom i z)
      _ = (h : ℝ)^m * (1 / (h : ℝ)) ^ ((q+4)*m) := by simp
      _ = _ := by
        rw [show (q+4)*m = m + (q+3)*m by ring, pow_add, ← mul_assoc, ← mul_pow,
          mul_one_div_cancel hp.ne', one_pow, one_mul]
  by_contra! bad
  have lt : 1 / (h : ℝ) < 1 := (div_lt_one hp).mpr gt
  have strict : (1 / (h : ℝ)) ^ ((q+3)*m) < (1 / (h : ℝ)) ^ n := by
    calc
      _ ≤ (1 / (h : ℝ)) ^ (n+1) := pow_le_pow_of_le_one (by positivity) lt.le bad
      _ < _ := by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) lt
  exact strict.not_ge ub

end QuantumSynergy
