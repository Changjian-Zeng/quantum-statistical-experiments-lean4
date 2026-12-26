import QuantumCommon.SpinTensor

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory

private theorem spin_tensor_left (c s : ℝ) (h : ℕ) :
    (spinLift h)ᴴ * tensorPowerMat (spinBits c s) h = spinMatrix c s h * (spinLift h)ᴴ := by
  ext i y
  let j : Fin (h + 1) := ⟨spinCount y, Nat.lt_succ_of_le (spin_count_le y)⟩
  have hp : 0 < (h.choose (spinCount y) : ℝ) := by exact_mod_cast Nat.choose_pos (spin_count_le y)
  rw [spin_tensor_layer, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [spinMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, spinLift, j,
      ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_inj, spinEntry, Real.sqrt_div hp.le]
    have hh := (Real.sqrt_pos.mpr hp).ne'
    field_simp
  · intro k _ hk
    have he : k.val ≠ spinCount y := fun he => hk (Fin.ext he)
    simp [spinLift, he]
  · simp

theorem spin_tensor_action (c s : ℝ) (h : ℕ) :
    tensorPowerMat (spinBits c s) h * spinLift h = spinLift h * spinMatrix c s h := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    spin_bits_self, spin_matrix_self] using congrArg Matrix.conjTranspose (spin_tensor_left c s h)

def spinDiag (p : ℝ) (h : ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℂ :=
  diagonal fun i => (((1-p) ^ (h-i.val) * p ^ i.val : ℝ) : ℂ)

private theorem spin_diag_power (p : ℝ) (h : ℕ) :
    tensorPowerMat (spinDiag p 1) h =
      diagonal (fun x : Fin h → Fin 2 => (((1-p) ^ (h-spinCount x) * p ^ spinCount x : ℝ) : ℂ)) := by
  ext x y
  rw [tensorPowerMat_apply, Matrix.diagonal_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    have hf (t : Fin h) : spinDiag p 1 (x t) (x t) = if x t = 1 then (p : ℂ) else ↑(1-p : ℝ) := by
      generalize x t = a; fin_cases a <;> simp [spinDiag]
    simp_rw [hf]
    have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => x t = 1)
    rw [Finset.card_univ, Fintype.card_fin] at ha
    have hd : (Finset.univ.filter (fun t => ¬ x t = 1)).card = h - spinCount x := by
      unfold spinCount
      omega
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hd, mul_comm,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    rfl
  · rw [ite_eq_right he]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [spinDiag, ht])

theorem spin_diag_action (p : ℝ) (h : ℕ) :
    tensorPowerMat (spinDiag p 1) h * spinLift h = spinLift h * spinDiag p h := by
  rw [spin_diag_power]
  ext x i
  by_cases he : i.val = spinCount x
  · simp [spinDiag, spinLift, he, mul_comm]
  · simp [spinDiag, spinLift, he]

end QuantumCommon
