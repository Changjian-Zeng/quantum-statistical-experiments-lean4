import Mathlib.Analysis.Matrix.Order

/-! Grouped diagonal observations on a finite extension of the state space.
Both input states are measured by the same deterministic grouping. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

section Grouping
variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- Measure in the coordinate basis, then forget all but the group label. -/
def groupedDiagonal (f : I → J) (M : Matrix I I ℂ) (j : J) : ℝ :=
  ∑ i, if f i = j then (M i i).re else 0

theorem groupedDiagonal_nonneg (f : I → J) {M : Matrix I I ℂ} (h : M.PosSemidef)
    (j : J) : 0 ≤ groupedDiagonal f M j := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  · exact le_rfl

theorem groupedDiagonal_sub (f : I → J) (M N : Matrix I I ℂ) (j : J) :
    groupedDiagonal f (M-N) j = groupedDiagonal f M j - groupedDiagonal f N j := by
  unfold groupedDiagonal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = j <;> simp [h]

variable [Fintype J]

theorem groupedDiagonal_sum (f : I → J) (M : Matrix I I ℂ) :
    ∑ j, groupedDiagonal f M j = M.trace.re := by
  unfold groupedDiagonal
  rw [Finset.sum_comm]
  simp [Matrix.trace, Complex.re_sum]

theorem groupedDiagonal_probability (f : I → J) {M : Matrix I I ℂ}
    (h : M.PosSemidef) (ht : M.trace = 1) :
    (∀ j, 0 ≤ groupedDiagonal f M j) ∧ ∑ j, groupedDiagonal f M j = 1 :=
  ⟨groupedDiagonal_nonneg f h, by rw [groupedDiagonal_sum, ht, Complex.one_re]⟩

/-- No minimality or disjointness of the two positive parts is required. -/
theorem groupedDiagonal_variation (f : I → J) (M N A B : Matrix I I ℂ)
    (diff : M-N = A-B) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (∑ j, |groupedDiagonal f M j - groupedDiagonal f N j|) ≤ A.trace.re + B.trace.re := by
  have row (j : J) :
      |groupedDiagonal f M j - groupedDiagonal f N j| ≤ groupedDiagonal f A j + groupedDiagonal f B j := by
    rw [← groupedDiagonal_sub, diff, groupedDiagonal_sub]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (groupedDiagonal_nonneg f ha j),
        abs_of_nonneg (groupedDiagonal_nonneg f hb j)])
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)
  rwa [Finset.sum_add_distrib, groupedDiagonal_sum, groupedDiagonal_sum] at h

end Grouping

/-- Include the original five coordinates, padding every other entry by zero. -/
def zeroPad (E : Type*) (Y : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5 ⊕ E) (Fin 5 ⊕ E) ℂ := fun i j =>
  match i, j with
  | .inl x, .inl y => Y x y
  | _, _ => 0

variable {E : Type*} [Fintype E]

/-- All extra coordinates are reported as the empty flag. -/
def fiveObservation (M : Matrix (Fin 5 ⊕ E) (Fin 5 ⊕ E) ℂ) : Fin 5 → ℝ :=
  groupedDiagonal (Sum.elim id (fun _ => 0)) M

theorem fiveObservation_apply (M : Matrix (Fin 5 ⊕ E) (Fin 5 ⊕ E) ℂ) (i : Fin 5) :
    fiveObservation M i = (M (.inl i) (.inl i)).re +
      if i = 0 then ∑ j : E, (M (.inr j) (.inr j)).re else 0 := by
  unfold fiveObservation groupedDiagonal
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · by_cases h : i = 0
    · subst i
      simp
    · simp [h, Ne.symm h]

theorem fiveObservation_zeroPad (E : Type*) [Fintype E] (Y : Matrix (Fin 5) (Fin 5) ℂ) :
    fiveObservation (zeroPad E Y) = fun i => (Y i i).re := by
  funext i
  simp [fiveObservation_apply, zeroPad]

theorem padded_perturbation (Y : Matrix (Fin 5) (Fin 5) ℂ) (u : Fin 5 → ℝ)
    (hY : ∀ i, (Y i i).re = u i) (U A B : Matrix (Fin 5 ⊕ E) (Fin 5 ⊕ E) ℂ)
    (e : ℝ) (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad E Y = A-B) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ta : A.trace.re ≤ e) (tb : B.trace.re ≤ e) :
    (∀ i, 0 ≤ fiveObservation U i) ∧ (∑ i, fiveObservation U i) = 1 ∧
      (∑ i, |fiveObservation U i - u i|) ≤ 2*e := by
  let f : Fin 5 ⊕ E → Fin 5 := Sum.elim id (fun _ => 0)
  obtain ⟨hn, hs⟩ := groupedDiagonal_probability f hu ht
  refine ⟨hn, hs, ?_⟩
  have hz : fiveObservation (zeroPad E Y) = u := (fiveObservation_zeroPad E Y).trans (funext hY)
  rw [← hz, two_mul]
  exact (groupedDiagonal_variation f U _ A B diff ha hb).trans (add_le_add ta tb)

end QuantumFlags
