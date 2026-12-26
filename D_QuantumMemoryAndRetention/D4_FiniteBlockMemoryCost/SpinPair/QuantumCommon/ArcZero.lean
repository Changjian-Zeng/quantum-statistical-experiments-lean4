import QuantumCommon.ArcMatrixIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}
variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_diagonal_comm (hU : Uᴴ * U = 1) (hu : U 1 0 = 0) (p : ℝ) :
    U * spinDiag p 1 = spinDiag p 1 * U := by
  have hu₀ : U 0 0 ≠ 0 := by
    intro ht
    have hx := arc_column hU
    simp [ht,hu] at hx
  have hu₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hU
  simp [Matrix.mul_apply,Fin.sum_univ_two,hu,hu₀] at hu₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinDiag,hu,hu₁,mul_comm]

theorem arc_zero_entry (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (ht : (Wᴴ * V) 1 0 = 0) (r : ℝ) :
    V * spinDiag r 1 * Vᴴ = W * spinDiag r 1 * Wᴴ := by
  have hc := arc_diagonal_comm (arc_change hW hV) ht r
  have hh : W * (Wᴴ * V) = V := by
    rw [← Matrix.mul_assoc,mul_eq_one_comm.mp hW,Matrix.one_mul]
  calc
    _ = W * ((Wᴴ*V)*spinDiag r 1) * Vᴴ := by rw [← Matrix.mul_assoc W,hh]
    _ = _ := by
      rw [hc, ← Matrix.mul_assoc W, Matrix.mul_assoc, Matrix.mul_assoc Wᴴ V,
        mul_eq_one_comm.mp hV,Matrix.mul_one]

theorem arc_relative_nonneg (hW : Wᴴ * W = 1) (hr : 0 < r) (hr' : r < 1/2)
    (hx : IsQuantumState X) :
    0 ≤ arcRelative X (W * spinDiag r 1 * Wᴴ) ∧
    (arcRelative X (W * spinDiag r 1 * Wᴴ) ≤ 0 → X = W * spinDiag r 1 * Wᴴ) := by
  obtain ⟨V,z,hV,hz,hz',rfl⟩ := spin_diagonalize X hx
  rw [arc_relative_formula hW hV hz hz' hr hr',arcField]
  have h₁ := arc_div_closed hz hz' hr hr'
  have h₂ := spin_slope_pos hr hr'
  have h₃ := Complex.normSq_nonneg ((Wᴴ*V) 1 0)
  have h₄ := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*z by linarith) h₂.le) h₃
  constructor
  · linarith only [h₁,sq_nonneg (z-r),h₄]
  intro h
  have he : z = r := by
    by_contra hn
    linarith only [h,h₁,h₄,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  subst z
  apply arc_zero_entry hW hV
  by_contra hn
  have h₅ : 0 < Complex.normSq ((Wᴴ*V) 1 0) := h₃.lt_of_ne
    (fun hh => hn (Complex.normSq_eq_zero.mp hh.symm))
  linarith only [h,h₁,sq_nonneg (r-r),mul_pos (mul_pos
    (show 0 < 1-2*r by linarith) h₂) h₅]

end QuantumCommon
