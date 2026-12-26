import QuantumCommon.SpinBranch

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory Polynomial

def spinSym (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :=
  (spinLift h)ᴴ * tensorPowerMat A h * spinLift h

private def symRow (A : Matrix (Fin 2) (Fin 2) ℂ) (h i : ℕ) : ℂ[X] :=
  (C (A 0 0) + C (A 0 1) * X) ^ (h-i) * (C (A 1 0) + C (A 1 1) * X) ^ i

private theorem sym_row_sum (A : Matrix (Fin 2) (Fin 2) ℂ) {h : ℕ} (x : Fin h → Fin 2)
    (j : ℕ) :
    ∑ y : Fin h → Fin 2, (if j = spinCount y then tensorPowerMat A h x y else 0) =
      (symRow A h (spinCount x)).coeff j := by
  let f := fun (t : Fin h) (a : Fin 2) => C (A (x t) a) * (if a = 1 then X else 1)
  have hl (t : Fin h) : ∑ a, f t a =
      if x t = 1 then C (A 1 0) + C (A 1 1) * X else C (A 0 0) + C (A 0 1) * X := by
    unfold f
    generalize x t = b
    fin_cases b <;> simp [Fin.sum_univ_two]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => x t = 1)
  rw [Finset.card_univ, Fintype.card_fin] at he
  have hd : (Finset.univ.filter (fun t => ¬ x t = 1)).card = h - spinCount x := by
    unfold spinCount
    omega
  calc
    _ = (∏ t, ∑ a, f t a).coeff j := by
      rw [Fintype.prod_sum (κ := fun _ : Fin h => Fin 2) f, finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro y _
      unfold f
      rw [Finset.prod_mul_distrib, ← _root_.map_prod, ← Finset.prod_filter,
        Finset.prod_const, coeff_C_mul_X_pow]
      rfl
    _ = _ := by
      simp_rw [hl]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hd, mul_comm]
      rfl

private def symGrid (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    Matrix (Fin (h+1)) (Fin (h+1)) ℂ :=
  Matrix.of fun i j => (Real.sqrt (h.choose i) : ℂ) *
    ((symRow A h i).coeff j * (((Real.sqrt (h.choose j))⁻¹ : ℝ) : ℂ))

private theorem sym_grid_action (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    tensorPowerMat A h * spinLift h = spinLift h * symGrid A h := by
  ext x j
  let i : Fin (h+1) := ⟨spinCount x, Nat.lt_succ_of_le (spin_count_le x)⟩
  have hp : 0 < (h.choose (spinCount x) : ℝ) := by exact_mod_cast Nat.choose_pos (spin_count_le x)
  have hn : (Real.sqrt (h.choose (spinCount x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  calc
    _ = (symRow A h (spinCount x)).coeff j * (((Real.sqrt (h.choose j))⁻¹ : ℝ) : ℂ) := by
      rw [← sym_row_sum, Finset.sum_mul, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : j.val = spinCount y <;> simp [spinLift, hy]
    _ = _ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [symGrid, spinLift, Matrix.of_apply, i, ite_true, Complex.ofReal_inv]
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      · intro k _ hk
        have he : k.val ≠ spinCount x := fun he => hk (Fin.ext he)
        simp [spinLift, he]

private theorem sym_grid_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    spinSym A h = symGrid A h := by
  rw [spinSym, Matrix.mul_assoc, sym_grid_action, ← Matrix.mul_assoc, spin_lift_unit,
    Matrix.one_mul]

theorem spin_sym_action (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    tensorPowerMat A h * spinLift h = spinLift h * spinSym A h := by
  rw [sym_grid_eq, sym_grid_action]

theorem spin_sym_star (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    (spinSym A h)ᴴ = spinSym Aᴴ h := by
  rw [spinSym, spinSym, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, tensorPowerMat_conjTranspose, Matrix.mul_assoc]

theorem spin_sym_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) :
    spinSym (A * B) h = spinSym A h * spinSym B h := by
  unfold spinSym
  rw [← tensorPowerMat_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (tensorPowerMat B h), spin_sym_action B,
    ← Matrix.mul_assoc]; rfl

theorem spin_sym_acts (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : Aᴴ = A) :
    spinActs A (spinSym A) := by
  refine ⟨ha, ?_, ?_, fun h => by rw [spin_sym_star, ha], spin_sym_action A⟩
  · rw [sym_grid_eq]
    ext i j
    fin_cases i; fin_cases j; simp [symGrid, symRow]
  · rw [sym_grid_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symGrid, symRow]

end QuantumCommon
