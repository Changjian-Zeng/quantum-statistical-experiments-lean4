import QuantumCommon.OrderSourceChainBase
import QuantumCommon.OrderShortSineOptimal
import QuantumCommon.MaskPrepareBase

/-! A two-level stochastic example beyond the restricted path class.
The two private symbols fill the entire residual mass. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 2500000

def shortLoopKernel (z : Fin 3 × Fin 2) (o : Fin 2 × Fin 2) : ℝ :=
  if z.1 = 0 then
    if o.1 = z.2 then (if o.2 = z.2 then 1/3 else 2/3) else 0
  else if z.1 = 1 then (if o = (0,0) then 1 else 0)
  else if o = (1,1) then 1 else 0

theorem short_loop_stochastic (z : Fin 3 × Fin 2) :
    (∀ o, 0 ≤ shortLoopKernel z o) ∧ ∑ o, shortLoopKernel z o = 1 := by
  constructor
  · intro o
    unfold shortLoopKernel
    split_ifs <;> norm_num
  · obtain ⟨a,b⟩ := z
    fin_cases a <;> fin_cases b <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,shortLoopKernel]

theorem short_loop_rows :
    let p : Fin 2 → ℝ := ![2/3,1/3]
    let q : Fin 2 → ℝ := ![1/3,2/3]
    ∀ o : Fin 2 × Fin 2,
      (∑ z : Fin 3 × Fin 2, (![3/5,2/5,0] z.1*p z.2)*shortLoopKernel z o)
        = bernLaw (4/5) o.1 * p o.2 ∧
      (∑ z : Fin 3 × Fin 2, (![3/5,0,2/5] z.1*q z.2)*shortLoopKernel z o)
        = bernLaw (1/5) o.1 * q o.2 := by
  rintro p q ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,shortLoopKernel,p,q,bernLaw]

theorem short_loop_beyond : (3/5:ℝ) ∉ shortPathScales 2 := by
  intro h
  have e := (short_sine_optimal (le_refl 2)).2 h
  rw [show ((2:ℕ):ℝ)+1 = 3 by norm_num,cos_pi_div_three] at e
  norm_num at e

theorem short_loop_exact :
    let K := diagLaw (![2/3,1/3] : Fin 2 → ℝ)
    let L := diagLaw (![1/3,2/3] : Fin 2 → ℝ)
    IsQuantumState K ∧ IsQuantumState L ∧ K * L ≠ 0 ∧
    Exact (binaryRows (crossLeft (3/5) ⊗ₖ K) (crossRight (3/5) ⊗ₖ L))
      (binaryRows (criticalA ⊗ₖ K) (criticalB ⊗ₖ L)) := by
  let p : Fin 2 → ℝ := ![2/3,1/3]
  let q : Fin 2 → ℝ := ![1/3,2/3]
  let r : Fin 2 → Fin 3 × Fin 2 → ℂ := ![
    fun a => ![((3/5:ℝ):ℂ),1-((3/5:ℝ):ℂ),0] a.1 * (p a.2:ℂ),
    fun a => ![((3/5:ℝ):ℂ),0,1-((3/5:ℝ):ℂ)] a.1 * (q a.2:ℂ)]
  intro K L
  refine ⟨diagonal_state p (by intro i; fin_cases i <;> norm_num [p])
      (by norm_num [p,Fin.sum_univ_two]),
    diagonal_state q (by intro i; fin_cases i <;> norm_num [q])
      (by norm_num [q,Fin.sum_univ_two]),?_,?_⟩
  · intro h
    have hu := congrArg (fun M : Sq (Fin 2) => M 0 0) h
    norm_num [K,L,diagLaw,diagonal_mul_diagonal] at hu
  have he : binaryRows (crossLeft (3/5) ⊗ₖ K) (crossRight (3/5) ⊗ₖ L) =
      fun i => diagonal (r i) := by
    unfold crossLeft crossRight K L diagLaw
    rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal]
    funext i
    fin_cases i <;> rfl
  rw [he,diagonal_exact_iff]
  refine ⟨fun z => diagLaw (shortLoopKernel z), fun z =>
    diagonal_state _ (short_loop_stochastic z).1 (short_loop_stochastic z).2,?_⟩
  intro i
  ext a b : 1
  unfold criticalA criticalB bernState K L diagLaw
  rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal]
  by_cases hab : a = b
  · subst b
    obtain ⟨a,b⟩ := a
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [r,p,q,Fintype.sum_prod_type,Fin.sum_univ_succ,shortLoopKernel,
        Matrix.sum_apply,binaryRows,bernLaw]
  · fin_cases i <;> simp [Matrix.sum_apply,binaryRows,hab]

end QuantumCommon
