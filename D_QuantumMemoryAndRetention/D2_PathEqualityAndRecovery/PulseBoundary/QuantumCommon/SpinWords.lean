import QuantumCommon.SpinNormal

noncomputable section

namespace QuantumCommon

open Polynomial

def spinCount {h : ℕ} (x : Fin h → Fin 2) : ℕ :=
  (Finset.univ.filter (fun t => x t = 1)).card

theorem spin_count_le {h : ℕ} (x : Fin h → Fin 2) : spinCount x ≤ h := by
  simpa only [spinCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := Finset.univ) (fun t => x t = 1)

private theorem spin_word_coeff {h : ℕ} (f : Fin h → Fin 2 → ℝ) (i : ℕ) :
    (∏ t, ∑ a, C (f t a) * (if a = 1 then X else 1)).coeff i =
      ∑ x : Fin h → Fin 2, if i = spinCount x then ∏ t, f t (x t) else 0 := by
  rw [Fintype.prod_sum (κ := fun _ : Fin h => Fin 2)
    (fun t a => C (f t a) * (if a = 1 then X else 1)), finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib, ← _root_.map_prod, ← Finset.prod_filter,
    Finset.prod_const, coeff_C_mul_X_pow]
  rfl

theorem spin_count_card (h i : ℕ) :
    (Finset.univ.filter (fun x : Fin h → Fin 2 => i = spinCount x)).card = h.choose i := by
  have he := spin_word_coeff (h := h) (fun _ _ => 1) i
  have ha : (∑ a : Fin 2, C (1 : ℝ) * (if a = 1 then X else 1)) = X + C 1 := by
    simp [Fin.sum_univ_two, add_comm]
  simp only [ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    coeff_X_add_C_pow, one_pow, one_mul, Finset.sum_boole] at he
  exact_mod_cast he.symm

def spinBit (c s : ℝ) (a b : Fin 2) : ℝ :=
  if b = 1 then (if a = 1 then -c else s) else (if a = 1 then s else c)

def spinBits (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => (spinBit c s a b : ℂ)

private theorem spin_column_poly (c s : ℝ) (b : Fin 2) :
    (∑ a : Fin 2, C (spinBit c s a b) * (if a = 1 then X else 1)) =
      if b = 1 then C s - C c * X else C c + C s * X := by
  by_cases hb : b = 1 <;> simp [Fin.sum_univ_two, spinBit, hb, sub_eq_add_neg]

theorem spin_word_poly (c s : ℝ) {h : ℕ} (y : Fin h → Fin 2) (i : ℕ) :
    ∑ x : Fin h → Fin 2, (if i = spinCount x then
      ∏ t, spinBit c s (x t) (y t) else 0) = spinCoeff c s h (spinCount y) i := by
  rw [← spin_word_coeff (fun t a => spinBit c s a (y t)) i]
  simp_rw [spin_column_poly]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => y t = 1)
  rw [Finset.card_univ, Fintype.card_fin] at he
  have hd : (Finset.univ.filter (fun t => ¬ y t = 1)).card = h - spinCount y := by
    unfold spinCount
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hd, mul_comm]
  rfl

end QuantumCommon
