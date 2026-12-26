import GramConstruction

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def spectralPart (V : Matrix H A ℂ) (g : A → I) (v : A → ℝ) (i : I) :=
  V * diagonal (fun a => if g a = i then (v a : ℂ) else 0) * Vᴴ

structure Retains (X : I → Mat H) (w : I → ℝ) (V : Matrix H A ℂ)
    (g : A → I) (v : A → ℝ) (Q : I → Mat H) : Prop where
  state : ∀ i, IsQuantumState (X i)
  weights : ∀ i, 0 ≤ w i
  normalized : grouped (Vᴴ * V) g
  pos : ∀ a, 0 < v a
  rest : ∀ i, (Q i).PosSemidef
  decomposition : ∀ i, (w i : ℂ) • X i = spectralPart V g v i + Q i

def discarded (Q : I → Mat H) := ∑ i, (Q i).trace.re

variable {X : I → Mat H} {w : I → ℝ} {V : Matrix H A ℂ} {g : A → I}
  {v : A → ℝ} {Q : I → Mat H}

omit [Fintype I] [DecidableEq H] in
theorem part_success (E : Mat H) (i : I) :
    (E * spectralPart V g v i).trace.re =
      ∑ a, if g a = i then v a * ((Vᴴ * E * V) a a).re else 0 := by
  rw [spectralPart,← Matrix.mul_assoc,trace_mul_comm _ Vᴴ]
  simp only [← Matrix.mul_assoc,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = i <;> simp [h,mul_comm]

omit [Fintype I] in
theorem kept_row (h : Retains X w V g v Q) (E : Mat H) (i : I) :
    w i * (1 - (E * X i).trace.re) =
      (∑ a, if g a = i then v a * (1 - ((Vᴴ * E * V) a a).re) else 0) +
      ((1-E) * Q i).trace.re := by
  calc
    _ = ((1-E) * ((w i : ℂ) • X i)).trace.re := by
      rw [Matrix.mul_smul,trace_smul,Matrix.sub_mul,Matrix.one_mul,trace_sub,
        (h.state i).2,smul_eq_mul,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
    _ = _ := by
      rw [h.decomposition,Matrix.mul_add,trace_add,Complex.add_re,part_success]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re,
        h.normalized a a rfl,ite_eq_left rfl,Complex.one_re]

theorem kept_error (h : Retains X w V g v Q) (M : Test I H) :
    columnLoss M V g v ≤ weighted w (error X M) ∧
    weighted w (error X M) ≤ columnLoss M V g v + discarded Q := by
  let r := fun i => ((1-M.op i) * Q i).trace.re
  have he : weighted w (error X M) = columnLoss M V g v + ∑ i, r i := by
    unfold weighted error
    simp only [kept_row h,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (positive_trace_product (M.effect i).2 (h.rest i)).1).1)
  apply add_le_add_right
  refine Finset.sum_le_sum fun i _ => ?_
  have hk := (Complex.nonneg_iff.mp (positive_trace_product (M.pos i) (h.rest i)).1).1
  unfold r
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  exact sub_le_self _ hk

theorem kept_bounds [Nonempty I] (h : Retains X w V g v Q)
    (hd : deviation (Vᴴ * V) < 1/4) :
    (1-deviation (Vᴴ * V)) * gramSum (Vᴴ * V) v ≤ optimum (weighted w) (error X) ∧
    optimum (weighted w) (error X) ≤
      (1+16*deviation (Vᴴ * V)) * gramSum (Vᴴ * V) v + discarded Q := by
  have : Nonempty (Test I H) := test_exists
  obtain ⟨lo,⟨M,hM⟩,_⟩ := finite_gram V h.normalized h.pos hd
  constructor
  · exact le_ciInf fun N => (lo N).trans (kept_error h N).1
  exact (opt_le (weighted_agg h.weights) (error_nonneg h.state) M).trans
    ((kept_error h M).2.trans (add_le_add_left hM _))

end MultipleDecisions
