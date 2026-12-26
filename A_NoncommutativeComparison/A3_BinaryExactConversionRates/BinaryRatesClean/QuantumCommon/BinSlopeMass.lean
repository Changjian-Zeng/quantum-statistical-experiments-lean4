import QuantumCommon.BinSlope

/-! A faithful auxiliary state and a unit vector on the same finite alphabet. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset
open scoped ComplexOrder

def binNorm (N : ℕ) : ℝ := ∑ i : Fin (N+1), ((2:ℝ)^i.val)⁻¹

def binAux (N : ℕ) (i : Fin (N+1)) : ℝ := (2^i.val * binNorm N)⁻¹

def binAnchor (N : ℕ) (i : Fin (N+1)) : ℂ := (Real.sqrt (binWeight N i.val) : ℂ)

theorem binNorm_formula (N : ℕ) : binNorm N = 2 - ((2:ℝ)^N)⁻¹ := by
  rw [binNorm, Fin.sum_univ_eq_sum_range (fun i : ℕ => ((2:ℝ)^i)⁻¹)]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ, mul_inv]
    ring

theorem binNorm_pos (N : ℕ) : 0 < binNorm N := by
  exact sum_pos (fun i _ => by positivity) univ_nonempty

theorem binNorm_lt (N : ℕ) : binNorm N < 2 := by
  rw [binNorm_formula]
  exact sub_lt_self _ (by positivity)

theorem binAux_pos (N : ℕ) (i : Fin (N+1)) : 0 < binAux N i := by
  have := binNorm_pos N
  unfold binAux
  positivity

theorem binAux_sum (N : ℕ) : (∑ i, binAux N i) = 1 := by
  simp only [binAux, mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (binNorm_pos N).ne'

theorem binAux_min (N : ℕ) (i : Fin (N+1)) : binAux N (Fin.last N) ≤ binAux N i := by
  have h := binNorm_pos N
  simp only [binAux, Fin.val_last]
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)) h.le

theorem binAux_lower (N : ℕ) (i : Fin (N+1)) : ((2:ℝ)^(N+1))⁻¹ < binAux N i := by
  apply lt_of_lt_of_le _ (binAux_min N i)
  have h := binNorm_pos N
  simp only [binAux, Fin.val_last, pow_succ]
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  exact mul_lt_mul_of_pos_left (binNorm_lt N) (by positivity)

theorem binAux_state (N : ℕ) : State (realDiag (binAux N)) := by
  refine ⟨realDiag_pos (binAux_pos N), ?_⟩
  rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, binAux_sum, Complex.ofReal_one]

theorem binWeight_pos (N : ℕ) (i : Fin (N+1)) : 0 < binWeight N i.val := by
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)

theorem binWeight_sum (N : ℕ) : (∑ i : Fin (N+1), binWeight N i.val) = 1 := by
  have h (j : ℕ) : binMean N (fun _ => 1) j = 1 := by
    induction N generalizing j with
    | zero => simp [binMean, binWeight]
    | succ N ih => rw [binMean_succ, ih, ih]; norm_num
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [binMean, mul_one] using h 0

theorem binAnchor_pos (N : ℕ) (i : Fin (N+1)) : 0 < binAnchor N i :=
  Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (binWeight_pos N i), rfl⟩

theorem binAnchor_weight (N : ℕ) (i : Fin (N+1)) :
    star (binAnchor N i) * binAnchor N i = (binWeight N i.val : ℂ) := by
  rw [binAnchor, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (binWeight_pos N i).le]

theorem binAnchor_unit (N : ℕ) : star (binAnchor N) ⬝ᵥ binAnchor N = 1 := by
  simp only [dotProduct, Pi.star_apply, binAnchor_weight, ← Complex.ofReal_sum,
    binWeight_sum, Complex.ofReal_one]

end QuantumCommon
