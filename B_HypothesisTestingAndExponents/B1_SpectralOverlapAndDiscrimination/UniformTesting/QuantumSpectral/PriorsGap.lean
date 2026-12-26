import QuantumSpectral.Pieces

/-! Separate tests and a common test can have distinct optimal values
even for two commuting, strictly positive alternatives. -/
noncomputable section
namespace QuantumSpectral.PriorExample
open Matrix Set
open scoped ComplexOrder MatrixOrder

abbrev Qubit := Mat (Fin 2)

def state (p : ℝ) : Qubit :=
  diagonal fun i => ((if i = 0 then p else 1-p : ℝ) : ℂ)

def pair (p : ℝ) : Set Qubit := {state p, state (1-p)}

theorem density {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    (state p).PosSemidef ∧ (state p).trace = 1 := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    apply Complex.zero_le_real.mpr
    split
    · exact lo
    · exact sub_nonneg.mpr hi
  · simp [state, Matrix.trace, Fin.sum_univ_two]

theorem faithful {p : ℝ} (lo : 0 < p) (hi : p < 1) : (state p).PosDef := by
  apply PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  split
  · exact lo
  · exact sub_pos.mpr hi

private theorem eff {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) : Eff (state p) := by
  have eq : 1-state p = state (1-p) := by
    ext i j
    by_cases e : i = j
    · subst j
      by_cases h : i = 0 <;> simp [state,h]
    · simp [state,e]
  exact ⟨(density lo hi).1, eq.symm ▸ (density (sub_nonneg.mpr hi)
    (sub_le_self 1 lo)).1⟩

theorem evaluate (p : ℝ) (T : Qubit) :
    risk (state p) (state (1/2)) T =
      1 + (1/2-p) * ((T 0 0).re - (T 1 1).re) := by
  simp [state, risk, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply, Complex.mul_re]
  ring

private theorem diag_bounds {T : Qubit} (ht : Eff T) (i : Fin 2) :
    0 ≤ (T i i).re ∧ (T i i).re ≤ 1 := by
  have l := (Complex.nonneg_iff.mp (ht.1.diag_nonneg (i := i))).1
  have u := (Complex.nonneg_iff.mp (ht.2.diag_nonneg (i := i))).1
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at u
  exact ⟨l, sub_nonneg.mp u⟩

theorem separate_threshold {p : ℝ} (h : p ≤ 1/2) (c : ℝ) :
    (∀ A ∈ pair p, ∃ T, Eff T ∧ risk A (state (1/2)) T ≤ c) ↔ 1/2+p ≤ c := by
  constructor
  · intro ok
    obtain ⟨T,ht,e⟩ := ok (state p) (by simp [pair])
    rw [evaluate] at e
    have b : -1 ≤ (T 0 0).re - (T 1 1).re := by
      linarith [(diag_bounds ht 0).1, (diag_bounds ht 1).2]
    linarith only [e, mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]
  · intro best A ha
    simp only [pair, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · refine ⟨state 0, eff le_rfl zero_le_one, ?_⟩
      rw [evaluate]
      simp [state]
      linarith
    · refine ⟨state 1, eff zero_le_one le_rfl, ?_⟩
      rw [evaluate]
      simp [state]
      linarith

theorem common_threshold (p c : ℝ) :
    (∃ T, Eff T ∧ ∀ A ∈ pair p, risk A (state (1/2)) T ≤ c) ↔ 1 ≤ c := by
  constructor
  · rintro ⟨T,_,ok⟩
    have l := ok (state p) (by simp [pair])
    have r := ok (state (1-p)) (by simp [pair])
    rw [evaluate] at l r
    linarith only [l,r]
  · intro h
    refine ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,?_⟩
    intro A ha
    simp only [pair, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> rw [evaluate] <;> simpa using h

theorem nonconvex_gap {p : ℝ} (lo : 0 ≤ p) (hi : p < 1/2) :
    (∀ A ∈ pair p, A.PosSemidef ∧ A.trace = 1 ∧ (0 < p → A.PosDef)) ∧
    (state (1/2)).PosDef ∧ (state (1/2)).trace = 1 ∧
    (∀ A ∈ pair p, ∃ T, Eff T ∧ risk A (state (1/2)) T ≤ 1/2+p) ∧
    ¬ (∃ T, Eff T ∧ ∀ A ∈ pair p, risk A (state (1/2)) T ≤ 1/2+p) := by
  refine ⟨?_, faithful (by norm_num) (by norm_num),
    (density (by norm_num) (by norm_num)).2, (separate_threshold hi.le _).mpr le_rfl, ?_⟩
  · intro A ha
    simp only [pair, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · obtain ⟨a,b⟩ := density lo (by linarith)
      exact ⟨a,b,fun h => faithful h (by linarith)⟩
    · obtain ⟨a,b⟩ := density (p := 1-p) (by linarith) (by linarith)
      exact ⟨a,b,fun h => faithful (by linarith) (by linarith)⟩
  · rw [common_threshold]
    linarith

end QuantumSpectral.PriorExample
