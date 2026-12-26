import QuantumCommon.IndexOrderParity

/-! Positive parity experiments with a variable likelihood ratio. -/

noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 450000

def indexScaleP (t : ℝ) (i : Fin 3) (x : Fin 4) : ℝ :=
  if x = 0 ∨ x = i.succ then 1/(2+2*t^4) else t^4/(2+2*t^4)

def indexScaleQ (t : ℝ) (i : Fin 3) (x : Fin 4) : ℝ :=
  if x = 0 ∨ x = i.succ then t^4/(2+2*t^4) else 1/(2+2*t^4)

def indexScaleX (t : ℝ) (i : Fin 3) : Sq (Fin 4) := diagonal (fun x => (indexScaleP t i x : ℂ))
def indexScaleY (t : ℝ) (i : Fin 3) : Sq (Fin 4) := diagonal (fun x => (indexScaleQ t i x : ℂ))

variable {t : ℝ}

theorem indexScaleP_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) (x : Fin 4) :
    0 < indexScaleP t i x := by
  have := ht.1
  unfold indexScaleP
  split <;> positivity

theorem indexScaleQ_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) (x : Fin 4) :
    0 < indexScaleQ t i x := by
  have := ht.1
  unfold indexScaleQ
  split <;> positivity

theorem indexScaleX_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) : (indexScaleX t i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexScaleP_pos ht i x)

theorem indexScaleY_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) : (indexScaleY t i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexScaleQ_pos ht i x)

theorem indexScaleX_state (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) :
    IsQuantumState (indexScaleX t i) := by
  refine ⟨(indexScaleX_pos ht i).posSemidef,?_⟩
  rw [indexScaleX,trace_diagonal,← Complex.ofReal_sum]
  have he : ∑ x, indexScaleP t i x = 1 := by
    have hd : 0 < 2+2*t^4 := by positivity
    fin_cases i <;> norm_num [Fin.sum_univ_succ,indexScaleP] <;> field_simp <;> ring
  rw [he,Complex.ofReal_one]

theorem indexScaleY_state (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Fin 3) :
    IsQuantumState (indexScaleY t i) := by
  refine ⟨(indexScaleY_pos ht i).posSemidef,?_⟩
  rw [indexScaleY,trace_diagonal,← Complex.ofReal_sum]
  have he : ∑ x, indexScaleQ t i x = 1 := by
    have hd : 0 < 2+2*t^4 := by positivity
    fin_cases i <;> norm_num [Fin.sum_univ_succ,indexScaleQ] <;> field_simp <;> ring
  rw [he,Complex.ofReal_one]

private theorem indexScale_strict (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    t^4/(2+2*t^4) < 1/(2+2*t^4) :=
  div_lt_div_of_pos_right (pow_lt_one₀ ht.1.le ht.2 (by decide)) (by positivity)

theorem indexScaleX_injective (ht : t ∈ Set.Ioo (0:ℝ) 1) : Function.Injective (indexScaleX t) := by
  intro i j h
  by_contra hij
  have e := congrArg (fun M : Sq (Fin 4) => M i.succ i.succ) h
  simp only [indexScaleX,diagonal_apply_eq,Complex.ofReal_inj] at e
  apply (indexScale_strict ht).ne'
  simpa [indexScaleP,hij] using e

theorem indexScaleY_injective (ht : t ∈ Set.Ioo (0:ℝ) 1) : Function.Injective (indexScaleY t) := by
  intro i j h
  by_contra hij
  have e := congrArg (fun M : Sq (Fin 4) => M i.succ i.succ) h
  simp only [indexScaleY,diagonal_apply_eq,Complex.ofReal_inj] at e
  apply (indexScale_strict ht).ne
  simpa [indexScaleQ,hij] using e

theorem indexScaleX_ne (ht : t ∈ Set.Ioo (0:ℝ) 1) : indexScaleX t 0 ≠ indexScaleX t 1 :=
  (indexScaleX_injective ht).ne (by decide)

theorem indexScaleY_ne (ht : t ∈ Set.Ioo (0:ℝ) 1) : indexScaleY t 0 ≠ indexScaleY t 1 :=
  (indexScaleY_injective ht).ne (by decide)

end QuantumCommon
