import QuantumSpectral.Basic

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def synth {α : Type} [Fintype α] (a : α → ℝ) (P : α → Mat ι) : Mat ι :=
  ∑ i, (a i : ℂ) • P i

def risk (A B T : Mat ι) : ℝ := (A * (1-T)).trace.re + (B*T).trace.re

private def atom (i : ι) : Mat ι := diagonal (Pi.single i 1)

private theorem atoms (a : ι → ℝ) :
    diagonal (fun i => (a i : ℂ)) = synth a (atom : ι → Mat ι) := by
  ext i j
  simp only [synth, atom, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply, mul_ite]
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem atom_mul (i j : ι) :
    atom i * atom j = if i = j then atom i else 0 := by
  unfold atom
  rw [diagonal_mul_diagonal]
  split
  · subst j
    congr 1
    funext k
    simp [Pi.single_apply]
  · rename_i ne
    rw [← diagonal_zero]
    congr 1
    funext k
    by_cases h : k = i
    · subst k
      simp [Pi.single_eq_of_ne ne]
    · simp [Pi.single_eq_of_ne h]

theorem hermitian_pieces {A : Mat ι} (ha : A.IsHermitian) :
    ∃ P : ι → Mat ι, (∀ i, Proj (P i)) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧
      A = synth ha.eigenvalues P := by
  let U : Mat ι := ha.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  let P (i : ι) := U * atom i * Uᴴ
  have hm (i j : ι) : P i * P j = U * (atom i * atom j) * Uᴴ := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  refine ⟨P, fun i => ⟨?_,?_⟩, fun i j h => ?_, ?_⟩
  · simp [P, atom, Matrix.mul_assoc]
  · simp [hm, atom_mul, show U * atom i * Uᴴ = P i from rfl]
  · simp [hm, atom_mul, h]
  · have hs : A = U * diagonal (fun i => (ha.eigenvalues i : ℂ)) * Uᴴ := ha.spectral_theorem
    refine hs.trans ?_
    rw [atoms]
    simp only [synth, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul, P]

theorem positive_pieces {A : Mat ι} (ha : A.PosSemidef) :
    ∃ (a : ι → ℝ) (P : ι → Mat ι), (∀ i, 0 ≤ a i) ∧ (∀ i, Proj (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ A = synth a P := by
  obtain ⟨P,hp,op,e⟩ := hermitian_pieces ha.1
  exact ⟨_,P,ha.eigenvalues_nonneg,hp,op,e⟩

theorem synth_trace {α : Type} [Fintype α] (a : α → ℝ) (P : α → Mat ι) (T : Mat ι) :
    (synth a P * T).trace.re = ∑ i, a i * (P i * T).trace.re := by
  simp [synth, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq ι] in
theorem proj_trace {P : Mat ι} (hp : Proj P) (T : Mat ι) :
    (Pᴴ * T * P).trace = (P*T).trace := by
  rw [hp.1, Matrix.trace_mul_cycle, hp.2]

omit [DecidableEq ι] in
theorem trace_pos {P T : Mat ι} (hp : Proj P) (ht : T.PosSemidef) :
    0 ≤ (P*T).trace.re := by
  rw [← proj_trace hp]
  exact (Complex.nonneg_iff.mp (ht.conjTranspose_mul_mul_same P).trace_nonneg).1

end QuantumSpectral
