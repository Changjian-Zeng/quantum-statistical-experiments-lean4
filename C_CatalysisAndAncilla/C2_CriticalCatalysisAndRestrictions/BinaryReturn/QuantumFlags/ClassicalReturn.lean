import QuantumFlags.MeasuredSeparation

/-! A necessary test for returning a positive classical register.
The same measurement at a fixed input tag must serve both hypotheses.
The number of tags is arbitrary and need not be bounded in advance. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder
variable {J : Type*} [Fintype J]

theorem product_entropy (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) (u : Fin 5 → ℝ) (su : ∑ i, u i = 1) :
    entropy (fun z : J × Fin 5 => a z.1*u z.2)
      (fun z : J × Fin 5 => b z.1*flagged Q z.2) = entropy u (flagged Q) + entropy a b := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  have h : ∀ j, entropy (fun i => a j * u i) (fun i => b j * flagged Q i) =
      a j * entropy u (flagged Q) + a j * Real.log (a j/b j) :=
    fun j => weighted_entropy _ _ su
      (fun i he => ((flagged_pos Q Q_pos i).ne' he).elim) (ha j) (hb j)
  unfold entropy at h
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ma, one_mul]

def ReturnsObservation (a b : J → ℝ) (u v : Fin 5 → ℝ) : Prop :=
  ∃ E : J → J × Fin 5 → Matrix SourceSpace SourceSpace ℂ,
    (∀ j i, (E j i).PosSemidef) ∧ (∀ j, ∑ i, E j i = 1) ∧
    (∀ z, ∑ j, a j * (sourceLeft * E j z).trace.re = a z.1 * u z.2) ∧
    (∀ z, ∑ j, b j * (sourceRight * E j z).trace.re = b z.1 * v z.2)

theorem no_classical_return (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) (u : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (su : ∑ i, u i = 1) (err : ∑ i, |u i - flagged P i| ≤ 2*(10*eta)) :
    ¬ ReturnsObservation a b u (flagged Q) := by
  rintro ⟨E,hp,hs,rowL,rowR⟩
  have hleft (j : J) (i : J × Fin 5) :
      0 ≤ (sourceLeft * E j i).trace.re := by
    by_cases hz : E j i = 0
    · simp [hz]
    exact (trace_positive_effect source_positive.1 (hp j i) hz).le
  have hright (j : J) (i : J × Fin 5) :
      0 ≤ (sourceRight * E j i).trace.re := by
    by_cases hz : E j i = 0
    · simp [hz]
    exact (trace_positive_effect source_positive.2 (hp j i) hz).le
  have hz (j : J) (i : J × Fin 5) :
      (sourceRight * E j i).trace.re = 0 → (sourceLeft * E j i).trace.re = 0 := by
    by_cases he : E j i = 0
    · simp [he]
    · exact fun f => ((trace_positive_effect source_positive.2 (hp j i) he).ne' f).elim
  have s (j : J) : ∑ i, (sourceLeft * E j i).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hs j, Matrix.mul_one,
      source_traces.1, Complex.one_re]
  have upper := classical_refinement a b (fun j i => (sourceLeft * E j i).trace.re)
    (fun j i => (sourceRight * E j i).trace.re) ha hb ma hleft hright s hz _
    (fun j => source_ceiling (E j) (hp j) (hs j))
  simp_rw [rowL,rowR] at upper
  rw [product_entropy a b ha hb ma u su] at upper
  linarith only [upper,tenfold_radius u hu su err]

theorem no_expanded_return (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) {D : Type*} [Fintype D] (U A B : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad D (target P) = A - B)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ta : A.trace.re ≤ 10*eta) (tb : B.trace.re ≤ 10*eta) :
    ¬ ReturnsObservation a b (fiveObservation U) (fiveObservation (zeroPad D (target Q))) := by
  obtain ⟨h,s,err⟩ := padded_perturbation (target P) (flagged P) (target_diagonal_re P)
    U A B _ hu ht diff hA hB ta tb
  rw [fiveObservation_zeroPad, funext (target_diagonal_re Q)]
  exact no_classical_return a b ha hb ma _ h s err

end QuantumFlags
