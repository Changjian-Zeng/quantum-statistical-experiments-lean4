import QuantumCommon.IndexDegreeFamily
import QuantumCommon.Operational

/-! Tensor powers of joint diagonal readings and exact conversion at prescribed lengths. -/
noncomputable section
namespace QuantumCommon
open BlockDiagMemory
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {X : τ → ι → ℝ} {Y : τ → κ → ℝ} {w : ι → ℝ} {δ : ℝ}

theorem indexDiagReading_law (hw : ∀ i, 0 < w i) (hx : ∀ t i, 0 < X t i)
    (n : ℕ) (s : τ → ℝ) :
    indexDiagReading (law w n) (fun t => law (X t) n) s = indexDiagReading w X s ^ n := by
  unfold indexDiagReading
  have he := Fintype.prod_sum (fun (_ : Fin n) (i : ι) =>
    w i * Real.exp (∑ t, s t * Real.log (X t i / w i)))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [he]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hlog (t : τ) : Real.log (law (X t) n u / law w n u) =
      ∑ k, Real.log (X t (u k) / w (u k)) := by
    unfold law
    rw [← Finset.prod_div_distrib,
      Real.log_prod (fun k _ => (div_pos (hx t (u k)) (hw (u k))).ne')]
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm, Real.exp_sum, Finset.prod_mul_distrib]
  rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- A single ordinary channel converts all rows at the same pair of block lengths. -/
theorem indexDegree_joint_blocks (r : τ) (hx : ∀ t i, 0 < X t i) (hy : ∀ t j, 0 < Y t j)
    (hδ : 0 < δ) {n m : ℕ} (h : ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
      indexDiagReading (X r) X s ^ n = indexDiagReading (Y r) Y s ^ m) :
    plainBlocks (fun t => diagLaw (X t)) (fun t => diagLaw (Y t)) n m := by
  have hx' : ∀ t u, 0 < law (X t) n u := fun t u => Finset.prod_pos fun k _ => hx t (u k)
  have hy' : ∀ t u, 0 < law (Y t) m u := fun t u => Finset.prod_pos fun k _ => hy t (u k)
  have he : Exact (fun t => diagLaw (law (X t) n)) (fun t => diagLaw (law (Y t) m)) := by
    refine indexDegree_joint_exact (X := fun t => law (X t) n) (Y := fun t => law (Y t) m)
      r hx' hy' hδ ?_
    intro s hs
    rw [indexDiagReading_law (hx r) hx, indexDiagReading_law (hy r) hy, h s hs]
  simpa only [plainBlocks, diagLaw, law_diag] using he

end QuantumCommon
