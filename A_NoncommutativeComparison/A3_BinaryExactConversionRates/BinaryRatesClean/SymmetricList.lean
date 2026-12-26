import MatrixPrefix

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms SingleSign CongruentForms QCert Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℝ}

def symList (x : D → ℝ) (n : ℕ) (t : ↥(typeSet D n)) : ℝ :=
  ∏ i : Fin n, x (reprWord t i)

theorem symList_pos (px : ∀ i, 0 < x i) (n : ℕ) (t : ↥(typeSet D n)) :
    0 < symList x n t :=
  Finset.prod_pos fun _ _ => px _

theorem symList_word (x : D → ℝ) {n : ℕ} (t : ↥(typeSet D n)) (u : Fin n → D)
    (h : wordType u = t.val) : symList x n t = ∏ i, x (u i) := by
  obtain ⟨σ, e⟩ := word_permutation (h.trans (repr_type t).symm)
  rw [symList, e]
  exact Equiv.prod_comp σ (fun i => x (u i))

theorem sym_diagonal (x : D → ℝ) (n : ℕ) :
    symAct (diagonal (fun i => (x i : ℂ))) n =
      diagonal (fun t => (symList x n t : ℂ)) := by
  let A := diagonal (fun i => (x i : ℂ))
  let B := diagonal (fun t => (symList x n t : ℂ))
  have e : wpow (Fin n) A * symColumn D n = symColumn D n * B := by
    unfold A B
    rw [diagonal_word]
    ext u t : 1
    rw [diagonal_mul, mul_diagonal]
    by_cases h : wordType u = t.val
    · rw [symList_word x t u h, Complex.ofReal_prod, mul_comm]
    · simp [symColumn, h]
  change (symColumn D n)ᴴ * wpow (Fin n) A * symColumn D n = B
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, sym_iso, Matrix.one_mul]

theorem symList_peak [Nonempty D] (px : ∀ i, 0 < x i)
    (n : ℕ) [Nonempty ↥(typeSet D n)] : peak (symList x n) = peak x ^ n := by
  rw [← peak_tensor px n]
  apply le_antisymm
  · exact peak_le fun t =>
      le_peak (fun u : Fin n → D => ∏ i, x (u i)) (reprWord t)
  · apply peak_le
    intro u
    let t : ↥(typeSet D n) := ⟨wordType u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
    exact (symList_word x t u rfl).symm.le.trans (le_peak _ t)

end ExteriorPowers

#print axioms ExteriorPowers.symList
#print axioms ExteriorPowers.symList_pos
#print axioms ExteriorPowers.symList_word
#print axioms ExteriorPowers.sym_diagonal
#print axioms ExteriorPowers.symList_peak
