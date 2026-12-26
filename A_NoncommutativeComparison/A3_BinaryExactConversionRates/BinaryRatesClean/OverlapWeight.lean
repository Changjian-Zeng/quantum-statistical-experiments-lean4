import LeakPower
noncomputable section
namespace RegularBridge
open Real Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]

def overlapWeight (T : Matrix D L ℂ) (j : L) (i : D) : ℝ := (star (T i j) * T i j).re

omit [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D] in
theorem overlap_pos (T : Matrix D L ℂ) (j : L) (i : D) : 0 ≤ overlapWeight T j i :=
  (Complex.nonneg_iff.mp (star_mul_self_nonneg (T i j))).1

omit [Fintype L] [DecidableEq D] in
theorem overlap_total {T : Matrix D L ℂ} (ht : Tᴴ*T = 1) (j : L) :
    ∑ i, overlapWeight T j i = 1 := by
  have e := congrArg (fun M : Sq L => (M j j).re) ht
  simpa [overlapWeight, Matrix.mul_apply, Complex.re_sum] using e

omit [Fintype L] [DecidableEq L] in
theorem overlap_diag (T : Matrix D L ℂ) (a : D → ℝ) (j : L) :
    ((Tᴴ * realDiag a * T) j j).re = ∑ i, overlapWeight T j i * a i := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_apply,realDiag,diagonal_mul,overlapWeight,← mul_assoc,mul_comm _ (a i : ℂ),
    mul_assoc,Complex.re_ofReal_mul,mul_comm]

omit [DecidableEq L] in
theorem overlap_trace (T : Matrix D L ℂ) (a : D → ℝ) :
    (Tᴴ * realDiag a * T).trace.re = ∑ i, (∑ j, overlapWeight T j i) * a i := by
  rw [Matrix.trace,Complex.re_sum]
  simp only [Matrix.diag_apply,overlap_diag,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem label_of_overlap [Nonempty L] {J : Type} {N : ℕ} {g s : ℝ}
    {d : J → ℝ} {a : D → ℝ} {T : Matrix D L ℂ} (ht : Tᴴ*T = 1) (ha : ∀ i, 0 < a i)
    (hm : (Tᴴ * realDiag a * T).trace.re ≤ exp (-g)) (e : J ≃ (Fin N → L))
    (eq : ∀ j, d j = ∏ k, ((Tᴴ * realDiag (fun i => a i ^ (-s)) * T)
      (e j k) (e j k)).re ^ (-1/s)) :
    LabelFamily d g s N := by
  rw [overlap_trace] at hm
  exact ⟨L,D,inferInstance,inferInstance,inferInstance,a,overlapWeight T,e,ha,
    overlap_pos T,overlap_total ht,hm,fun j => by simpa only [overlap_diag] using eq j⟩

end RegularBridge
#print axioms RegularBridge.overlapWeight
#print axioms RegularBridge.overlap_pos
#print axioms RegularBridge.overlap_total
#print axioms RegularBridge.overlap_diag
#print axioms RegularBridge.overlap_trace
#print axioms RegularBridge.label_of_overlap
