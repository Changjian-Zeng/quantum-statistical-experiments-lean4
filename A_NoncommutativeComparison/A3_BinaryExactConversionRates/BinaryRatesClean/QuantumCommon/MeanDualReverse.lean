import QuantumCommon.MeanDualFrame

/-! Nonorthogonal label preparation strictly contracts a diagonal
difference. This rules out even positive trace-preserving recovery. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {u v : ℝ}

theorem mean_output_difference (u v : ℝ) :
    meanOutput u v (4/5) - meanOutput u v (1/5) =
      ((3/5 * (u^2-v^2):ℝ):ℂ) • (letterState (0 : Fin 2) - letterState 1) := by
  rw [mean_output_entries,mean_output_entries]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [letterState] <;> ring

theorem mean_output_noncommuting (hv : 0 < v) (hu : v < u) :
    meanOutput u v (4/5) * meanOutput u v (1/5) ≠
      meanOutput u v (1/5) * meanOutput u v (4/5) := by
  intro e
  have hz : (meanOutput u v (4/5) * meanOutput u v (1/5) -
      meanOutput u v (1/5) * meanOutput u v (4/5)) 0 1 = 0 := by rw [e,sub_self]; rfl
  have hh : (meanOutput u v (4/5) * meanOutput u v (1/5) -
      meanOutput u v (1/5) * meanOutput u v (4/5)) 0 1 =
        ((6/5*u*v*(u^2-v^2):ℝ):ℂ) := by
    rw [mean_output_entries,mean_output_entries]
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
    simp
    ring
  have h : 0 < (6/5:ℝ)*u*v*(u^2-v^2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (hv.trans hu)) hv) (by nlinarith)
  rw [hh] at hz
  exact h.ne' (by exact_mod_cast hz)

theorem mean_output_no_reverse (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    ¬ PositiveExact (binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5)))
      (binaryRows criticalA criticalB) := by
  rintro ⟨T,hT⟩
  have ha : T.act (meanOutput u v (4/5)) = criticalA := hT 0
  have hb : T.act (meanOutput u v (1/5)) = criticalB := hT 1
  have he := congrArg T.act (mean_output_difference u v)
  rw [map_sub,map_smul,map_sub,ha,hb] at he
  let P := T.act (letterState (0 : Fin 2))
  let Q := T.act (letterState (1 : Fin 2))
  have hp : P.PosSemidef := T.positive _ (letter_state _).1
  have hq : Q.PosSemidef := T.positive _ (letter_state _).1
  have ht : P.trace.re = 1 := by
    unfold P
    rw [T.trace_eq,(letter_state _).2,Complex.one_re]
  rw [trace,Fin.sum_univ_two,diag_apply,diag_apply,Complex.add_re] at ht
  have h₀ : (P 0 0).re - (Q 0 0).re ≤ 1 := by
    linarith [(Complex.nonneg_iff.mp (hp.diag_nonneg (i:=1))).1,
      (Complex.nonneg_iff.mp (hq.diag_nonneg (i:=0))).1]
  have h₁ : (criticalA - criticalB) 0 0 =
      ((3/5*(u^2-v^2):ℝ):ℂ) * (P 0 0 - Q 0 0) := by
    rw [he,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  have h₂ := congrArg Complex.re h₁
  rw [Complex.re_ofReal_mul,Complex.sub_re] at h₂
  norm_num [criticalA,criticalB,bernState,bernLaw] at h₂
  have hle := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ (3/5:ℝ)*(u^2-v^2) from mul_nonneg (by norm_num) (by nlinarith))
  nlinarith

end QuantumCommon
