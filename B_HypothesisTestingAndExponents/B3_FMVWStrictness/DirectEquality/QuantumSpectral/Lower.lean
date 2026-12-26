import QuantumSpectral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! The lower bound uses the orthogonality within each family of projections.
The projections on one side need not sum to the identity. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι]

private theorem lower_nonneg (Y : Mat ι) : 0 ≤ sq Y :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

private theorem lower_add (X Y : Mat ι) : sq (X + Y) ≤ 2 * (sq X + sq Y) := by
  have h := lower_nonneg (X - Y)
  simp only [sq, conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re] at h ⊢
  linarith

private theorem lower_project {P : Mat ι} (hp : Proj P) (Y : Mat ι) :
    sq (P * Y) = (Yᴴ * P * Y).trace.re := by
  rw [sq, conjTranspose_mul, hp.1, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hp.2,
    Matrix.mul_assoc]

private theorem lower_overlap {P Q : Mat ι} (hp : Proj P) (hq : Proj Q) :
    sq (P * Q) = (P * Q).trace.re := by
  rw [lower_project hp, hq.1, Matrix.trace_mul_cycle, hq.2, Matrix.trace_mul_comm]

variable [DecidableEq ι]

private theorem lower_residual {T : Mat ι} (ht : Eff T) :
    (T - T * T).PosSemidef := by
  have eq : T - T * T = (1 - T)ᴴ * T * (1 - T) + Tᴴ * (1 - T) * T := by
    rw [ht.1.isHermitian.eq, ht.2.isHermitian.eq]
    noncomm_ring
  rw [eq]
  exact (ht.1.conjTranspose_mul_mul_same _).add (ht.2.conjTranspose_mul_mul_same _)

private theorem lower_effect {T : Mat ι} (ht : Eff T) (Y : Mat ι) :
    sq (T * Y) ≤ (Yᴴ * T * Y).trace.re := by
  have h := (Complex.nonneg_iff.mp
    ((lower_residual ht).conjTranspose_mul_mul_same Y).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  rw [sq, conjTranspose_mul, ht.1.isHermitian.eq]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp h

private theorem lower_bessel {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Mat ι) (hp : ∀ i, Proj (P i))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (Y : Mat ι) :
    (∑ i, sq (P i * Y)) ≤ sq Y := by
  let S := ∑ i, P i
  have herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sum, fun i => (hp i).1]
  have idem : S * S = S := by
    unfold S
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · exact (hp i).2
    · exact fun j _ hji => op i j hji.symm
    · simp
  have compl : Proj (1 - S) := by
    refine ⟨by rw [conjTranspose_sub, conjTranspose_one, herm], ?_⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, idem, sub_self, sub_zero]
  have residual := lower_nonneg ((1 - S) * Y)
  rw [lower_project compl, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub,
    Complex.sub_re] at residual
  calc (∑ i, sq (P i * Y)) = (Yᴴ * S * Y).trace.re := by
        simp only [S, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
          fun i => lower_project (hp i)]
    _ ≤ sq Y := sub_nonneg.mp residual

private theorem lower_pair {P Q T : Mat ι} (hp : Proj P) (hq : Proj Q) (ht : Eff T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b * (P * Q).trace.re ≤
      2 * (a * sq (Q * ((1 - T) * P)) + b * sq (P * (T * Q))) := by
  let X := P * ((1 - T) * Q)
  let Y := P * (T * Q)
  have split : P * Q = X + Y := by
    simp only [X, Y, ← Matrix.mul_add, ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]
  have rev : sq X = sq (Q * ((1 - T) * P)) := by
    have he : Xᴴ = Q * ((1 - T) * P) := by
      simp only [X, conjTranspose_mul, hp.1, hq.1, ht.2.isHermitian.eq, Matrix.mul_assoc]
    rw [← he, sq, sq, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  calc min a b * (P * Q).trace.re = min a b * sq (X + Y) := by
        rw [← lower_overlap hp hq, split]
    _ ≤ min a b * (2 * (sq X + sq Y)) :=
        mul_le_mul_of_nonneg_left (lower_add X Y) (le_min ha hb)
    _ = 2 * (min a b * sq X + min a b * sq Y) := by rw [mul_left_comm, mul_add]
    _ ≤ 2 * (a * sq X + b * sq Y) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) (lower_nonneg X))
            (mul_le_mul_of_nonneg_right (min_le_right a b) (lower_nonneg Y))) (by norm_num)
    _ = _ := by rw [rev]

theorem lower {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a : α → ℝ) (b : β → ℝ) (P : α → Mat ι) (Q : β → Mat ι)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0)
    (T : Mat ι) (ht : Eff T) :
    cost a b P Q ≤ 2 * ((∑ i, a i * err true T (P i)) + ∑ j, b j * err false T (Q j)) := by
  have ht' : Eff (1 - T) := ⟨ht.2, by rw [sub_sub_cancel]; exact ht.1⟩
  let A (i : α) (j : β) := a i * sq (Q j * ((1 - T) * P i))
  let B (i : α) (j : β) := b j * sq (P i * (T * Q j))
  have row (i : α) : (∑ j, A i j) ≤ a i * err true T (P i) := by
    unfold A
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((lower_bessel Q hq oq _).trans (lower_effect ht' (P i))) (ha i)
  have col (j : β) : (∑ i, B i j) ≤ b j * err false T (Q j) := by
    unfold B
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((lower_bessel P hp op _).trans (lower_effect ht (Q j))) (hb j)
  calc cost a b P Q ≤ ∑ i, ∑ j, 2 * (A i j + B i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          lower_pair (hp i) (hq j) ht (ha i) (hb j)
    _ = 2 * ((∑ i, ∑ j, A i j) + ∑ j, ∑ i, B i j) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := B)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (Finset.sum_le_sum fun i _ => row i)
          (Finset.sum_le_sum fun j _ => col j)) (by norm_num)

end QuantumSpectral
