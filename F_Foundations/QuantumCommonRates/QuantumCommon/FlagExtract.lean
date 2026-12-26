import QuantumCommon.FlagWords

/-! The same two-outcome POVM for both rows produces a consumable flag. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Only the first row has a positive flag probability before mixing. The
measurement is independent of the unknown row and of the mixing weight. -/
theorem extract_flag_uniform (B A E : Matrix ι ι ℂ) (p : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hA : (E*A).trace = 0) (hB : (E*B).trace = (p:ℂ)) :
    ∃ Φ : CPTPMap ι (Fin 2), ∀ (e : ℝ) (i : Fin 2),
      Φ.apply (![(((1-e:ℝ):ℂ) • B + (e:ℂ) • A),A] i) = flagSingle ((1-e)*p) i := by
  let F : Fin 2 → Matrix ι ι ℂ := ![1-E,E]
  have hpos (j : Fin 2) : (F j).PosSemidef := by
    fin_cases j
    · exact hEc
    · exact hE
  have hsum : ∑ j, F j = 1 := by simp [Fin.sum_univ_two,F]
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.channel_of_effects F hpos hsum
  refine ⟨Φ,fun e i => ?_⟩
  rw [hΦ]
  apply congrArg diagonal
  funext j
  fin_cases i <;> fin_cases j <;> simp [F,flagLaw,Matrix.mul_add, Matrix.sub_mul,
    hb.2,ha.2,hA,hB]
  ring

theorem extract_flag (B A E : Matrix ι ι ℂ) (p e : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hA : (E*A).trace = 0) (hB : (E*B).trace = (p:ℂ))
    (_hp : 0 < p) (_hp' : p ≤ 1) (_he : 0 ≤ e) (_he' : e ≤ 1) :
    Exact (![(((1-e:ℝ):ℂ) • B + (e:ℂ) • A),A] : Fin 2 → Matrix ι ι ℂ)
      (flagSingle ((1-e)*p)) := by
  obtain ⟨Φ,hΦ⟩ := extract_flag_uniform B A E p hb ha hE hEc hA hB
  exact ⟨Φ,hΦ e⟩

end QuantumCommon
