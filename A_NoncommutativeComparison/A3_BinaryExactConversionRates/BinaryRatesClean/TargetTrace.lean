import WeightedRead

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert Real WindowBridge
open scoped MatrixOrder ComplexOrder

variable {I α β : Type} [Fintype I] [DecidableEq I] [Fintype α] [Fintype β]
    {A : α → Sq I} {M : β → Sq I}

def overlap (A : α → Sq I) (M : β → Sq I) (k : α × β) : ℝ :=
  (A k.1 * M k.2).trace.re

theorem overlap_nonneg (pa : ProjectionFamily A) (pm : ProjectionFamily M)
    (k : α × β) : 0 ≤ overlap A M k :=
  (Complex.nonneg_iff.mp (positive_trace_product
    (atAngle_proj_pos (pa.herm k.1) (pa.idem k.1))
    (atAngle_proj_pos (pm.herm k.2) (pm.idem k.2))).1).1

omit [DecidableEq I] in
theorem overlap_product (A : α → Sq I) (M : β → Sq I) (a : α → ℝ) (m : β → ℝ) :
    (∑ k : α × β, overlap A M k * (m k.2 * a k.1)) =
      ((binEval M m) * (binEval A a)).trace.re := by
  rw [Matrix.trace_mul_comm, Fintype.sum_prod_type_right]
  simp only [binEval,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,overlap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem overlap_first (pm : ProjectionFamily M) (A : α → Sq I) (a : α → ℝ) :
    (∑ k : α × β, overlap A M k * a k.1) = (binEval A a).trace.re := by
  have t : binEval M (fun _ => 1) = 1 := by simpa [binEval] using pm.total
  simpa only [one_mul,t,Matrix.one_mul] using overlap_product A M a (fun _ => 1)

theorem overlap_second (pa : ProjectionFamily A) (M : β → Sq I) (m : β → ℝ) :
    (∑ k : α × β, overlap A M k * m k.2) = (binEval M m).trace.re := by
  have t : binEval A (fun _ => 1) = 1 := by simpa [binEval] using pa.total
  simpa only [mul_one,t,Matrix.mul_one] using overlap_product A M (fun _ => 1) m

theorem weighted_trace {a : α → ℝ} {m : β → ℝ} {s v : ℝ}
    (pa : ProjectionFamily A) (pm : ProjectionFamily M)
    (hm : ∀ i, 0 < m i) (ha : ∀ i, 0 ≤ a i) (hv : 0 < v)
    (total : (binEval M m).trace.re = v)
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) :
    let p := (1-s)⁻¹
    let left := v^(-s) * ((binEval M (fun j => (m j)^s)) * (binEval A a)).trace.re
    let right := ((binEval A (fun i => (a i)^p)).trace.re)^((1:ℝ)/p)
    (0 < s → left ≤ right) ∧ (s < 0 → right ≤ left) := by
  intro p left right
  have e := weighted_read (a := fun k : α × β => a k.1) (m := fun k => m k.2)
    (fun k => hm k.2) (fun k => ha k.1) (overlap_nonneg pa pm) hv
    ((overlap_second pa M m).trans total) hs hu ne
  dsimp only at e
  rw [overlap_product A M a (fun j => (m j)^s),
    overlap_first pm A (fun i => (a i)^p)] at e
  exact e

end RegularBridge
#print axioms RegularBridge.overlap
#print axioms RegularBridge.overlap_nonneg
#print axioms RegularBridge.overlap_product
#print axioms RegularBridge.overlap_first
#print axioms RegularBridge.overlap_second
#print axioms RegularBridge.weighted_trace
