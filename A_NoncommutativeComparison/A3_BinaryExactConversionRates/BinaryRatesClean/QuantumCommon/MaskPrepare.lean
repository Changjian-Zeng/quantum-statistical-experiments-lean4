import QuantumCommon.MaskPrepareBase
import QuantumCommon.MaskNoise

/-! Exact simulation of arbitrary quantum outputs by one shared erasure
symbol and two private symbols. When a private symbol never occurs its
preparation is immaterial. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B W : Sq I} {x y : ℝ}

omit [DecidableEq I] in
theorem residual_state (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hw : IsQuantumState W) (hp : (A - (x : ℂ) • W).PosSemidef) :
    ∃ R : Sq I, IsQuantumState R ∧ (1-(x:ℂ)) • R + (x:ℂ) • W = A := by
  have he : (A - (x:ℂ) • W).trace = 1 - (x:ℂ) := by
    rw [trace_sub,trace_smul,ha.2,hw.2,smul_eq_mul,mul_one]
  rcases hx.2.eq_or_lt with h | h
  · have hz := hp.trace_eq_zero_iff.mp (he.trans (by simp [h]))
    refine ⟨W,hw,?_⟩
    rw [sub_eq_zero.mp hz, show 1-(x:ℂ) = 0 by simp [h],zero_smul,zero_add]
  · have ht : (1-(x:ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr h).ne'
    have hn : (0:ℂ) ≤ (1-(x:ℂ))⁻¹ := by
      have hu : (0:ℝ) ≤ (1-x)⁻¹ := (inv_pos.mpr (sub_pos.mpr h)).le
      exact_mod_cast hu
    refine ⟨(1-(x:ℂ))⁻¹ • (A - (x:ℂ) • W), ⟨hp.smul hn,?_⟩, ?_⟩
    · rw [trace_smul,he,smul_eq_mul,inv_mul_cancel₀ ht]
    · rw [smul_inv_smul₀ ht,sub_add_cancel]

theorem ternary_exact_iff (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) :
    Exact (ternary x y) (binaryRows A B) ↔
      ∃ W : Sq I, IsQuantumState W ∧ (A - (x:ℂ) • W).PosSemidef ∧
        (B - (y:ℂ) • W).PosSemidef := by
  let r : Fin 2 → Fin 3 → ℂ := ![![1-(x:ℂ), (x:ℂ),0],![0,(y:ℂ),1-(y:ℂ)]]
  have he : ternary x y = fun i => diagonal (r i) := by funext i; fin_cases i <;> rfl
  rw [he,diagonal_exact_iff]
  constructor
  · rintro ⟨R,hR,hout⟩
    have hA : (1-(x:ℂ)) • R 0 + (x:ℂ) • R 1 = A := by
      simpa [r,binaryRows,Fin.sum_univ_succ] using hout 0
    have hB : (1-(y:ℂ)) • R 2 + (y:ℂ) • R 1 = B := by
      simpa [r,binaryRows,Fin.sum_univ_succ,add_comm] using hout 1
    refine ⟨R 1,hR 1,?_,?_⟩
    · rw [← hA,add_sub_cancel_right]
      exact (hR 0).1.smul (show (0:ℂ) ≤ 1-(x:ℂ) by exact_mod_cast sub_nonneg.mpr hx.2)
    · rw [← hB,add_sub_cancel_right]
      exact (hR 2).1.smul (show (0:ℂ) ≤ 1-(y:ℂ) by exact_mod_cast sub_nonneg.mpr hy.2)
  · rintro ⟨W,hw,hA,hB⟩
    obtain ⟨P,hp,hx'⟩ := residual_state hx ha hw hA
    obtain ⟨Q,hq,hy'⟩ := residual_state hy hb hw hB
    refine ⟨![P,W,Q],?_,?_⟩
    · intro i
      fin_cases i
      · exact hp
      · exact hw
      · exact hq
    · intro i
      fin_cases i
      · simpa [r,binaryRows,Fin.sum_univ_succ] using hx'
      · simpa [r,binaryRows,Fin.sum_univ_succ,add_comm] using hy'

end QuantumCommon