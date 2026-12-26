import QuantumSpectral.DominanceOrder
import Mathlib.Analysis.Matrix.PosDef

/-! Two matched tensor moments force every positive atom to equal the target. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] {m : ℕ} {A : I → Space m} {C : Space m} {w : I → ℝ}

theorem equal_trace_block (ht : ∀ i, (A i).trace = C.trace) (hw : Prior w)
    {n : ℕ} (h : MixedDom A C n w) :
    ∑ i, w i • matTensorPow (A i) n = matTensorPow C n := by
  have pos := Matrix.le_iff.mp h
  apply sub_eq_zero.mp
  apply pos.trace_eq_zero_iff.mp
  simp only [trace_sub, trace_sum, trace_smul, matTensorPow_trace, ht, ← Finset.sum_smul,
    hw.2, one_smul, sub_self]

private theorem two_moments (ht : ∀ i, (A i).trace = C.trace) (hw : Prior w)
    (h1 : MixedDom A C 1 w) (h2 : MixedDom A C 2 w) (a b : Fin m) :
    (∑ i, w i • ((A i a b - C a b) * (A i b a - C b a))) = 0 := by
  have first (u v : Fin m) : (∑ i, w i • A i u v) = C u v := by
    let idx (x : Fin m) := (tupleEquivPow m 1).symm (fun _ => x)
    have e := congrArg (fun M : Space (m^1) => M (idx u) (idx v)) (equal_trace_block ht hw h1)
    simpa only [idx,Matrix.sum_apply,Matrix.smul_apply,matTensorPow_apply_tuple,
      Fin.prod_univ_one] using e
  have second : (∑ i, w i • (A i a b * A i b a)) = C a b * C b a := by
    let idx (x y : Fin m) := (tupleEquivPow m 2).symm ![x,y]
    have e := congrArg (fun M : Space (m^2) => M (idx a b) (idx b a)) (equal_trace_block ht hw h2)
    simpa [idx,Matrix.sum_apply,Matrix.smul_apply,matTensorPow_apply_tuple,
      Fin.prod_univ_two] using e
  have cross : (∑ i, w i • (A i a b * C b a)) = C a b * C b a := by
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, first]
  have other : (∑ i, w i • (C a b * A i b a)) = C a b * C b a := by
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, first]
  simp only [sub_mul, mul_sub, smul_sub, Finset.sum_sub_distrib, second, cross, other,
    ← Finset.sum_smul, hw.2, one_smul, sub_self]

theorem equal_trace (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (ht : ∀ i, (A i).trace = C.trace) {w : I → ℝ} (hw : Prior w)
    (h1 : MixedDom A C 1 w) (h2 : MixedDom A C 2 w) : ∀ i, 0 < w i → A i = C := by
  intro i hi
  ext a b
  have pos (j : I) :
      0 ≤ w j • ((A j a b - C a b) * (A j b a - C b a)) := by
    apply smul_nonneg (hw.1 j)
    rw [← (ha j).isHermitian.apply b a, ← hc.isHermitian.apply b a, ← star_sub]
    exact mul_star_self_nonneg _
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp
    (two_moments ht hw h1 h2 a b) i (Finset.mem_univ i)
  rw [smul_eq_zero_iff_right hi.ne', ← (ha i).isHermitian.apply b a,
    ← hc.isHermitian.apply b a, ← star_sub, mul_star_self_eq_zero, sub_eq_zero] at e
  exact e

/-- Tracing out the last slot preserves domination when the common trace is nonzero. -/
theorem equal_trace_down (ht : ∀ i, (A i).trace = C.trace) (htc : C.trace ≠ 0)
    (hw : Prior w) {n : ℕ} (h : MixedDom A C (n+1) w) : MixedDom A C n w := by
  apply le_of_eq
  symm
  ext a b
  let idx (x : Fin (m^n)) (j : Fin m) : Fin (m^(n+1)) := finProdFinEquiv (x,j)
  have entry (Z : Space m) (j : Fin m) :
      matTensorPow Z (n+1) (idx a j) (idx b j) = matTensorPow Z n a b * Z j j := by
    simp only [idx,matTensorPow,matTensor_apply,Equiv.symm_apply_apply]
  have e (j : Fin m) :
      (∑ i, w i • (matTensorPow (A i) n a b * A i j j)) =
        matTensorPow C n a b * C j j := by
    have eq := congrArg (fun M : Space (m^(n+1)) => M (idx a j) (idx b j))
      (equal_trace_block ht hw h)
    simpa only [Matrix.sum_apply,Matrix.smul_apply,entry] using eq
  apply mul_right_cancel₀ htc
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  have diag (i : I) : ∑ j, A i j j = C.trace := ht i
  have dc : ∑ j, C j j = C.trace := rfl
  have all := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
    (fun j _ => e j)
  rw [Finset.sum_comm] at all
  simp only [← Finset.mul_sum, diag, dc, ← smul_mul_assoc,
    ← Finset.sum_mul] at all
  exact all

/-- A single block of length at least two already detects every positive atom. -/
theorem equal_trace_single (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (ht : ∀ i, (A i).trace = C.trace) {w : I → ℝ} (hw : Prior w)
    {n : ℕ} (hn : 2 ≤ n) (h : MixedDom A C n w) : ∀ i, 0 < w i → A i = C := by
  by_cases zero : C.trace = 0
  · intro i _
    rw [(ha i).trace_eq_zero_iff.mp ((ht i).trans zero), hc.trace_eq_zero_iff.mp zero]
  have second : MixedDom A C 2 w := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => exact h
    | succ k ih => exact ih (equal_trace_down ht zero hw h)
  exact equal_trace ha hc ht hw (equal_trace_down ht zero hw second) second

end QuantumSpectral
