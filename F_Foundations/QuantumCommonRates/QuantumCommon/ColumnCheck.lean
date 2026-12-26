import QuantumCommon.Memory

/-! # A column-by-column rank test fails on three pure qubit states

The three columns are e₀, e₁ and (3 e₀ + 4 e₁)/5. Their joint Gram
matrix is realized by the columns themselves. A rank-one Kraus family
fixing e₀ and e₁ erases every off-diagonal entry of its output.
-/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Normalized preparations with one column per hypothesis. -/
def checkPrep (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun j _ => ![![1,0], ![0,1], ![3/5,4/5]] i j

def checkState (i : Fin 3) := checkPrep i * (checkPrep i)ᴴ

theorem check_states (i : Fin 3) : IsQuantumState (checkState i) := by
  refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
  fin_cases i <;> norm_num [checkState, checkPrep, trace, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]

/-- The relaxation keeps the full Gram equality and all output equations, but
measures rank separately on each hypothesis within every branch. -/
theorem check_weak_gram :
    ∃ r : ℕ, ∃ B : Fin r → Matrix (Fin 2) (Σ _ : Fin 3, Fin 1) ℂ,
      (∀ t i, (columns (B t) i).rank ≤ 1) ∧
      (∑ t, (B t)ᴴ * B t) =
        (assemble (δ := fun _ : Fin 3 => Fin 1) checkPrep)ᴴ * assemble checkPrep ∧
      ∀ i, (∑ t, columns (B t) i * (columns (B t) i)ᴴ) = checkState i := by
  refine ⟨1, fun _ => assemble checkPrep, ?_, ?_, ?_⟩
  · intro t i
    exact (rank_le_card_width _).trans (by simp)
  · rw [Fintype.sum_unique]
  · intro i
    rw [Fintype.sum_unique]
    rfl

private theorem fixed_basis_kraus (Φ : CPTPMap (Fin 2) (Fin 2))
    (i j : Fin 2) (hij : i ≠ j)
    (hf : Φ.apply (single j j 1) = single j j 1) :
    ∀ t, Φ.kraus t i j = 0 := by
  have hs : ∑ t, Φ.kraus t i j * star (Φ.kraus t i j) = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i i) hf
    fin_cases i <;> fin_cases j <;> simp_all [CPTPMap.apply, CPMap.apply,
      Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  have hn : ∀ t ∈ Finset.univ, 0 ≤ Φ.kraus t i j * star (Φ.kraus t i j) :=
    fun t _ => mul_star_self_nonneg _
  intro t
  exact mul_star_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hs t (Finset.mem_univ _))

/-- A rank-one Kraus family fixing the basis states cannot preserve coherence. -/
theorem fixed_basis_dephases (Φ : CPTPMap (Fin 2) (Fin 2))
    (hr : ∀ t, (Φ.kraus t).rank ≤ 1)
    (h₀ : Φ.apply (single 0 0 1) = single 0 0 1)
    (h₁ : Φ.apply (single 1 1 1) = single 1 1 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Φ.apply X 0 1 = 0 := by
  have h10 := fixed_basis_kraus Φ 1 0 (by decide) h₀
  have h01 := fixed_basis_kraus Φ 0 1 (by decide) h₁
  simp only [CPTPMap.apply, CPMap.apply, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  have hd : (Φ.kraus t).det = 0 := by
    by_contra h
    have h' := hr t
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at h'
    omega
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hd
  rcases mul_eq_zero.mp hd with h|h <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, h]

theorem check_no_single : ¬ ViaMemory 1 checkState checkState := by
  rw [memory_rank_iff]
  rintro ⟨Φ,hr,h⟩
  have e₀ : checkState 0 = single 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [checkState, checkPrep, Matrix.mul_apply]
  have e₁ : checkState 1 = single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [checkState, checkPrep, Matrix.mul_apply]
  have he := fixed_basis_dephases Φ hr (e₀ ▸ h 0) (e₁ ▸ h 1) (checkState 2)
  rw [h] at he
  norm_num [checkState, checkPrep, Matrix.mul_apply] at he

/-- The exact memory cost is two, whereas the relaxed criterion accepts one. -/
theorem check_memory_exact (k : ℕ) :
    ViaMemory k checkState checkState ↔ 2 ≤ k := by
  constructor
  · intro h
    by_contra hk
    exact check_no_single (memory_mono (by omega : k ≤ 1) h)
  · intro hk
    rw [memory_rank_iff]
    refine ⟨CPTPMap.id (Fin 2), fun t => ?_, fun i => CPTPMap.id_apply _⟩
    exact (rank_le_card_height _).trans (by simpa using hk)

/-- No other choice of branches can repair the failed joint rank test at k = 1. -/
theorem check_no_joint_gram :
    ¬ ∃ r : ℕ, ∃ B : Fin r → Matrix (Fin 2) (Σ _ : Fin 3, Fin 1) ℂ,
      (∀ t, (B t).rank ≤ 1) ∧
      (∑ t, (B t)ᴴ * B t) =
        (assemble (δ := fun _ : Fin 3 => Fin 1) checkPrep)ᴴ * assemble checkPrep ∧
      ∀ i, (∑ t, columns (B t) i * (columns (B t) i)ᴴ) = checkState i := by
  intro h
  apply check_no_single
  rw [memory_rank_iff]
  exact (joint_gram_iff (δ := fun _ : Fin 3 => Fin 1) 1 le_rfl checkPrep checkState).mpr h

end QuantumCommon
