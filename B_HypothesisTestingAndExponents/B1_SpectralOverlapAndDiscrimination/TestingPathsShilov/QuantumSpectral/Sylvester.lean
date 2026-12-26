import QuantumSpectral.Pieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The harmonic overlap and a finite-dimensional Sylvester equation.
A zero denominator means both eigenvalues vanish, and the corresponding
pair contributes zero to the weighted trace. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {α β : Type} [Fintype α] [Fintype β]

def harmonic (a : α → ℝ) (b : β → ℝ)
    (P : α → Mat (Fin m)) (Q : β → Mat (Fin m)) : ℝ :=
  ∑ i, ∑ j, (a i * b j / (a i + b j)) * (P i * Q j).trace.re

private theorem scalar_compare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b/(a+b) ≤ min a b ∧ min a b ≤ 2*(a*b/(a+b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  constructor
  · apply le_min
    · rw [div_le_iff₀ h]
      nlinarith [sq_nonneg a]
    · rw [div_le_iff₀ h]
      nlinarith [sq_nonneg b]
  · rw [← mul_div_assoc, le_div_iff₀ h]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      nlinarith [mul_le_mul_of_nonneg_left hab ha]
    · rw [min_eq_right hba]
      nlinarith [mul_le_mul_of_nonneg_left hba hb]

private theorem pair_nonnegative {P Q : Mat (Fin m)} (hp : Proj P) (hq : Proj Q) :
    0 ≤ (P * Q).trace.re := by
  apply trace_pos hp
  have h := posSemidef_conjTranspose_mul_self Q
  rwa [hq.1, hq.2] at h

theorem harmonic_le_cost (a : α → ℝ) (b : β → ℝ)
    (P : α → Mat (Fin m)) (Q : β → Mat (Fin m))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j)) :
    harmonic a b P Q ≤ cost a b P Q :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_compare (ha i) (hb j)).1 (pair_nonnegative (hp i) (hq j))

theorem cost_le_twice_harmonic (a : α → ℝ) (b : β → ℝ)
    (P : α → Mat (Fin m)) (Q : β → Mat (Fin m))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j)) :
    cost a b P Q ≤ 2 * harmonic a b P Q := by
  simp only [cost, harmonic, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_compare (ha i) (hb j)).2 (pair_nonnegative (hp i) (hq j))

private theorem scalar_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - b/(a+b))*b = a*b/(a+b) := by
  by_cases h : a+b = 0
  · have eq : b = 0 := by linarith
    simp [eq]
  field_simp
  ring

private theorem synth_right [DecidableEq α] (a : α → ℝ) (P : α → Mat (Fin m))
    (hp : ∀ i, Proj (P i)) (op : ∀ i j, i ≠ j → P i * P j = 0) (i : α) :
    synth a P * P i = (a i : ℂ) • P i := by
  simp only [synth, Matrix.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_eq_single i]
  · rw [(hp i).2]
  · intro j _ ne
    rw [op j i ne, smul_zero]
  · simp

private theorem synth_left [DecidableEq β] (b : β → ℝ) (Q : β → Mat (Fin m))
    (hq : ∀ j, Proj (Q j)) (oq : ∀ i j, i ≠ j → Q i * Q j = 0) (j : β) :
    Q j * synth b Q = (b j : ℂ) • Q j := by
  simp only [synth, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_eq_single j]
  · rw [(hq j).2]
  · intro i _ ne
    rw [oq j i ne.symm, smul_zero]
  · simp

theorem sylvester {m : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a : α → ℝ) (b : β → ℝ) (P : α → Mat (Fin m)) (Q : β → Mat (Fin m))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0)
    (sp : ∑ i, P i = 1) (sq : ∑ j, Q j = 1) :
    ∃ X Y : Mat (Fin m), X + Y = 1 ∧ synth a P * X = Y * synth b Q ∧
      (synth a P * X).trace.re = harmonic a b P Q := by
  let x (i : α) (j : β) := b j / (a i + b j)
  let L (i : α) (j : β) := (x i j : ℂ) • (P i * Q j)
  let R (i : α) (j : β) := ((1 - x i j : ℝ) : ℂ) • (P i * Q j)
  let W (i : α) (j : β) := ((a i * b j / (a i + b j) : ℝ) : ℂ) • (P i * Q j)
  have pair (i : α) (j : β) : L i j + R i j = P i * Q j := by
    unfold L R
    rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
  have left (i : α) (j : β) : synth a P * L i j = W i j := by
    unfold L W x
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, synth_right a P hp op, Matrix.smul_mul,
      smul_smul, ← Complex.ofReal_mul, mul_comm _ (a i), ← mul_div_assoc]
  have right (i : α) (j : β) : R i j * synth b Q = W i j := by
    unfold R W x
    rw [Matrix.smul_mul, Matrix.mul_assoc, synth_left b Q hq oq, Matrix.mul_smul,
      smul_smul, ← Complex.ofReal_mul, scalar_split (ha i) (hb j)]
  refine ⟨∑ i, ∑ j, L i j, ∑ i, ∑ j, R i j, ?_, ?_, ?_⟩
  · simp only [← Finset.sum_add_distrib, pair, ← Matrix.mul_sum, sq, Matrix.mul_one, sp]
  · simp only [Matrix.mul_sum, Matrix.sum_mul, left, right]
  · simp only [Matrix.mul_sum, left, W, Matrix.trace_sum, Complex.re_sum, harmonic,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

end QuantumSpectral
