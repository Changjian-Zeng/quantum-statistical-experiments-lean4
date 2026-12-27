import SepBase
namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal


variable {k : ℕ}

theorem t_pos (hk : 2 ≤ k) : 0 < t k := by
  have : 0 < k := by omega
  rw [t_eq]
  positivity

theorem kt_small (hk : 2 ≤ k) : 2 * k * t k < 1 := by
  have g : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [t_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem t_small (hk : 2 ≤ k) : 2 * t k < 1 := by
  have g : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [t_pos hk,kt_small hk]

theorem w_le (hk : 2 ≤ k) : w k ≤ k * t k := by
  have e := one_add_mul_le_pow (a := -t k) (by linarith [t_small hk]) k
  rw [← sub_eq_add_neg] at e
  unfold w
  linarith

theorem t_le_w (hk : 2 ≤ k) : t k ≤ w k := by
  have e := pow_le_of_le_one (a := 1 - t k) (by linarith [t_small hk])
    (by linarith [t_pos hk]) (show k ≠ 0 by omega)
  unfold w
  linarith

theorem w_small (hk : 2 ≤ k) : 2 * w k < 1 := by
  linarith [w_le hk,kt_small hk]

theorem w_pos (hk : 2 ≤ k) : 0 < w k := lt_of_lt_of_le (t_pos hk) (t_le_w hk)

theorem center_state : IsQuantumState center := by
  have e : center * centerᴴ = center := by
    ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num [center, mul_apply, Fin.sum_univ_two]
  exact ⟨e ▸ posSemidef_self_mul_conjTranspose center, by
    norm_num [center,trace, Fin.sum_univ_two]⟩

theorem side_state (s : Bool) : IsQuantumState (side s) := by
  have e : side s * (side s)ᴴ = side s := by
    ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]; cases s <;> fin_cases i <;> fin_cases j <;>
      norm_num [side, mul_apply, Fin.sum_univ_two]
  exact ⟨e ▸ posSemidef_self_mul_conjTranspose (side s), by
    cases s <;> norm_num [side,trace, Fin.sum_univ_two]⟩

theorem mix_state (s : Bool) {u : ℝ} (h : 0 ≤ u) (g : u ≤ 1) : IsQuantumState (mix s u) := by
  rw [mix_eq]
  refine ⟨(center_state.1.smul (sub_nonneg.mpr g)).add ((side_state s).1.smul h), ?_⟩
  rw [trace_add, trace_smul, trace_smul, center_state.2, (side_state s).2, ← add_smul,
    sub_add_cancel, one_smul]

theorem mix_pd (s : Bool) {u : ℝ} (h : 0 < u) (g : u < 1) : (mix s u).PosDef := by
  rw [(mix_state s h.le g.le).1.posDef_iff_isUnit, isUnit_iff_isUnit_det]
  have e : (mix s u).det = (↑(u * (1-u) / 2) : ℂ) := by
    cases s <;> norm_num [det_fin_two, mix, center, side, ← Complex.coe_smul] <;> ring
  rw [e, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
  exact (by have := sub_pos.mpr g; positivity : 0 < u * (1-u) / 2).ne'

theorem src_state (hk : 2 ≤ k) (i : Fin 3) : IsQuantumState (src k i) := by
  have hw := w_pos hk
  have hl := w_small hk
  constructor
  · fin_cases i <;> simp [src, posSemidef_diagonal_iff] <;> intro j <;> fin_cases j <;>
      norm_num [Complex.nonneg_iff, Complex.le_def] <;> linarith
  · fin_cases i <;> norm_num [src,trace,Fin.sum_univ_succ]

theorem dst_state (hk : 2 ≤ k) (b : Bool) (i : Fin 3) : IsQuantumState (dst k b i) := by
  fin_cases i
  · exact center_state
  · exact mix_state false (t_pos hk).le (by linarith [t_small hk])
  · exact mix_state b (by linarith [t_pos hk] : 0 ≤ 2*t k) (t_small hk).le

end CatSep
