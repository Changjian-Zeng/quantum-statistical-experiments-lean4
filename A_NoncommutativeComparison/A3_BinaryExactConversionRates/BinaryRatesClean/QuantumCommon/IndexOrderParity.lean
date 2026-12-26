import QuantumCommon.MeanWitness

/-! A pair of faithful classical experiments on complementary parity classes. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 250000

def indexParityP (i : Fin 3) (x : Fin 4) : ℝ :=
  if x = 0 ∨ x = i.succ then 16/34 else 1/34

def indexParityQ (i : Fin 3) (x : Fin 4) : ℝ :=
  if x = 0 ∨ x = i.succ then 1/34 else 16/34

def indexParityR (i k : Fin 3) : ℝ := if i = k then 0 else 1/2

def indexParityX (i : Fin 3) : Sq (Fin 4) := diagonal (fun x => (indexParityP i x : ℂ))
def indexParityY (i : Fin 3) : Sq (Fin 4) := diagonal (fun x => (indexParityQ i x : ℂ))
def indexParityD (i : Fin 3) : Sq (Fin 3) := diagonal (fun k => (indexParityR i k : ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem indexParity_diag (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (he : ∑ i, p i = 1) :
    IsQuantumState (diagonal (fun i => (p i : ℂ))) := by
  refine ⟨PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hp i,rfl⟩),?_⟩
  rw [trace_diagonal,← Complex.ofReal_sum,he,Complex.ofReal_one]

omit [Fintype I] in
private theorem indexParity_diag_ne (p q : I → ℝ) (i : I) (h : p i ≠ q i) :
    diagonal (fun j => (p j : ℂ)) ≠ diagonal (fun j => (q j : ℂ)) := by
  intro he
  have ht := congrArg (fun M : Sq I => M i i) he
  apply h
  exact Complex.ofReal_injective (by simpa only [diagonal_apply_eq] using ht)

theorem indexParityP_pos (i : Fin 3) (x : Fin 4) : 0 < indexParityP i x := by
  unfold indexParityP
  split <;> norm_num

theorem indexParityQ_pos (i : Fin 3) (x : Fin 4) : 0 < indexParityQ i x := by
  unfold indexParityQ
  split <;> norm_num

theorem indexParityX_pos (i : Fin 3) : (indexParityX i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexParityP_pos i x)

theorem indexParityY_pos (i : Fin 3) : (indexParityY i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexParityQ_pos i x)

theorem indexParityX_state (i : Fin 3) : IsQuantumState (indexParityX i) := by
  refine indexParity_diag (indexParityP i) (fun x => (indexParityP_pos i x).le) ?_
  fin_cases i <;> norm_num [Fin.sum_univ_succ,indexParityP]

theorem indexParityY_state (i : Fin 3) : IsQuantumState (indexParityY i) := by
  refine indexParity_diag (indexParityQ i) (fun x => (indexParityQ_pos i x).le) ?_
  fin_cases i <;> norm_num [Fin.sum_univ_succ,indexParityQ]

theorem indexParityD_state (i : Fin 3) : IsQuantumState (indexParityD i) := by
  refine indexParity_diag (indexParityR i) ?_ ?_
  · intro k
    unfold indexParityR
    split <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_succ,indexParityR]

theorem indexParityX_ne : indexParityX 0 ≠ indexParityX 1 :=
  indexParity_diag_ne (indexParityP 0) (indexParityP 1) 1 (by norm_num [indexParityP])

theorem indexParityY_ne : indexParityY 0 ≠ indexParityY 1 :=
  indexParity_diag_ne (indexParityQ 0) (indexParityQ 1) 1 (by norm_num [indexParityQ])

end QuantumCommon
