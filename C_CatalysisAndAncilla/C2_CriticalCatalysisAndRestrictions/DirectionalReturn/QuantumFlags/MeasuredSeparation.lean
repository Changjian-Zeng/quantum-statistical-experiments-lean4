import QuantumFlags.SingleBound
import QuantumFlags.MeasureBlocks
import QuantumFlags.LogSum
import QuantumFlags.ObservationBridge

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

theorem flag_entropy : entropy (sourceWeight P) (sourceWeight Q) = 4/15 * entropy P Q := by
  have h := weighted_entropy P Q P_sum (fun i he => ((Q_pos i).ne' he).elim)
    (by norm_num : (0:ℝ) < 4/15) (by norm_num : (0:ℝ) < 4/15)
  rw [div_self (by norm_num : (4:ℝ)/15 ≠ 0), Real.log_one, mul_zero, add_zero] at h
  unfold entropy at h ⊢
  rw [Fin.sum_univ_succ]
  simp only [sourceWeight, Fin.cons_zero, Fin.cons_succ, div_self (by norm_num : (11:ℝ)/15 ≠ 0),
    Real.log_one, mul_zero, zero_add]
  exact h

theorem classical_refinement {I J : Type*} [Fintype I] [Fintype J]
    (a b : J → ℝ) (x y : J → I → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (ma : ∑ j, a j = 1)
    (hx : ∀ j i, 0 ≤ x j i) (hy : ∀ j i, 0 ≤ y j i)
    (sx : ∀ j, ∑ i, x j i = 1) (hs : ∀ j i, y j i = 0 → x j i = 0)
    (D : ℝ) (hd : ∀ j, entropy (x j) (y j) ≤ D) :
    entropy (fun i => ∑ j, a j * x j i) (fun i => ∑ j, b j * y j i) ≤ D + entropy a b := by
  have u := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    log_sum (fun j => a j*x j i) (fun j => b j*y j i)
      (fun j => mul_nonneg (ha j).le (hx j i))
      (fun j => mul_nonneg (hb j).le (hy j i))
      (fun j he => by rw [hs j i ((mul_eq_zero.mp he).resolve_left (hb j).ne'), mul_zero])
  rw [Finset.sum_comm (f := fun i j => a j*x j i * Real.log (a j*x j i / (b j*y j i)))] at u
  refine u.trans ?_
  calc
    _ ≤ ∑ j, (a j * D + a j * Real.log (a j/b j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (weighted_entropy _ _ (sx j) (hs j) (ha j) (hb j)).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left (hd j) (ha j).le) le_rfl)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ma, one_mul]; rfl

variable {I : Type*} [Fintype I]

theorem source_ceiling (E : I → Matrix SourceSpace SourceSpace ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    entropy (fun i => (sourceLeft * E i).trace.re) (fun i => (sourceRight * E i).trace.re) ≤
      Real.log 2 / 3 + eta + 4/15 * entropy P Q := by
  obtain ⟨pos,total,left,right⟩ := block_rows E hp hs
  simp_rw [left,right]
  rw [← flag_entropy]
  refine classical_refinement (sourceWeight P) (sourceWeight Q)
    (fun j i => (rho * blockE E j i).trace.re) (fun j i => (sigma * blockE E j i).trace.re)
    (source_weight_positive P P_pos) (source_weight_positive Q Q_pos) (source_mass P P_sum)
    (fun j i => (effect_support (pos j i)).1)
    (fun j i => (effect_support (pos j i)).2.1) ?_ (fun j i => (effect_support (pos j i)).2.2)
    _ (fun j => single_ceiling (blockE E j) (pos j) (total j))
  intro j
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, total j, Matrix.mul_one,
    pair_traces.1, Complex.one_re]

/-- Uniform over all finite input POVMs and all allowed output dimensions.
The positive decomposition is an explicit witness for the perturbation. -/
theorem measured_separation (E : I → Matrix SourceSpace SourceSpace ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1)
    {J : Type*} [Fintype J] (U A B : Matrix (Fin 5 ⊕ J) (Fin 5 ⊕ J) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad J (target P) = A - B)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ta : A.trace.re ≤ 10*eta) (tb : B.trace.re ≤ 10*eta) :
    entropy (fun i => (sourceLeft * E i).trace.re) (fun i => (sourceRight * E i).trace.re)
      + 8/1000000 < entropy (fiveObservation U) (fiveObservation (zeroPad J (target Q))) := by
  linarith only [source_ceiling E hp hs, expanded_margin U A B hu ht diff ha hb ta tb]

end QuantumFlags
