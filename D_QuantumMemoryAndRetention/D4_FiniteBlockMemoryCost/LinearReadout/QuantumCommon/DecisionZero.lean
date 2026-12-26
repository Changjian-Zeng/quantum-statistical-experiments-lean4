import QuantumCommon.ReadoutBinary
import QuantumCommon.PrefixProject

/-! Unambiguous first-stage testing of states with incomparable supports. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {P Q : Matrix F F ℂ}

private theorem decision_positive (hp : P.PosSemidef) (v : F → ℂ) (hv : P *ᵥ v ≠ 0) :
    0 < (star v ⬝ᵥ (P *ᵥ v)).re := by
  have hn := norm_pos_iff.mpr ((star_dotProduct_self_eq_zero_iff _).not.mpr hv)
  have h := (pow_pos hn 2).trans_le (psd_cauchy_schwarz hp v (P *ᵥ v))
  exact pos_of_mul_pos_left h (hp.re_dotProduct_nonneg _)

private theorem decision_scale (c : ℝ) (v : F → ℂ) (P : Matrix F F ℂ) :
    (((c : ℂ) • vecProj v) * P).trace.re = c * (star v ⬝ᵥ (P *ᵥ v)).re := by
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm, prefix_eval,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem decision_zero [DecidableEq F] (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hx : ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) (hy : ∃ w, P *ᵥ w = 0 ∧ Q *ᵥ w ≠ 0) :
    ∃ E : Fin 3 → Matrix F F ℂ, (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
      testRow E P 1 = 0 ∧ testRow E Q 0 = 0 ∧
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ testRow E P 2 ≤ η ∧ testRow E Q 2 ≤ η := by
  obtain ⟨v,hqv,hpv⟩ := hx
  obtain ⟨w,hpw,hqw⟩ := hy
  let T := vecProj v + vecProj w
  let c := 1 / (1 + T.trace.re)
  have ht : T.PosSemidef := (vecProj_posSemidef _).add (vecProj_posSemidef _)
  have ht' : 0 ≤ T.trace.re := (Complex.le_def.mp ht.trace_nonneg).1
  have hc : 0 < c := by unfold c; positivity
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc.le
  let A := (c : ℂ) • vecProj v
  let B := (c : ℂ) • vecProj w
  let D := 1 - (A + B)
  have ha : A.PosSemidef := (vecProj_posSemidef _).smul hc'
  have hb : B.PosSemidef := (vecProj_posSemidef _).smul hc'
  have hd : D.PosSemidef := by
    apply psd_le_one_of_trace_re_le_one (ha.add hb)
    rw [show A + B = (c : ℂ) • T by unfold T; rw [smul_add],
      trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold c
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hAP : 0 < (A * P).trace.re := by
    rw [show A = (c : ℂ) • vecProj v from rfl, decision_scale]
    exact mul_pos hc (decision_positive hp.1 v hpv)
  have hBQ : 0 < (B * Q).trace.re := by
    rw [show B = (c : ℂ) • vecProj w from rfl, decision_scale]
    exact mul_pos hc (decision_positive hq.1 w hqw)
  have hBP : (B * P).trace.re = 0 := by
    unfold B
    rw [decision_scale, hpw, dotProduct_zero, Complex.zero_re, mul_zero]
  have hAQ : (A * Q).trace.re = 0 := by
    unfold A
    rw [decision_scale, hqv, dotProduct_zero, Complex.zero_re, mul_zero]
  have hDP : (D * P).trace.re < 1 := by
    unfold D
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, trace_sub, trace_add, hp.2,
      Complex.sub_re, Complex.add_re, Complex.one_re, hBP]
    linarith
  have hDQ : (D * Q).trace.re < 1 := by
    unfold D
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, trace_sub, trace_add, hq.2,
      Complex.sub_re, Complex.add_re, Complex.one_re, hAQ]
    linarith
  refine ⟨![A,B,D], ?_, ?_, hBP, hAQ, max (1/2) (max (D * P).trace.re (D * Q).trace.re),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (max_lt hDP hDQ),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  · rw [Fin.sum_univ_three]
    change A + B + (1 - (A + B)) = 1
    exact add_sub_cancel _ _

end QuantumCommon
