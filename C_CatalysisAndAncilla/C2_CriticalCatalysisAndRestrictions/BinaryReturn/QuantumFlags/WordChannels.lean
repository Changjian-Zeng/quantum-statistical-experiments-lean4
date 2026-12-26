import QuantumFlags.ChannelOps
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Tensor powers of a channel. Each word of branch indices acts by the
product of its coordinate matrices, including the empty word. -/
noncomputable section
namespace QuantumFlags
open Matrix

variable {I O J R : Type} {n : ℕ}

private def coordMatrix (K : Fin n → Matrix O I ℂ) :
    Matrix (Fin n → O) (Fin n → I) ℂ :=
  Matrix.of fun i j => ∏ t, K t (i t) (j t)

private theorem coord_mul [Fintype J] (A : Fin n → Matrix O J ℂ)
    (B : Fin n → Matrix J I ℂ) :
    coordMatrix A * coordMatrix B = coordMatrix (fun t => A t * B t) := by
  ext i j
  simp only [coordMatrix, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t k => A t (i t) k * B t k (j t))).symm

private theorem coord_adj (A : Fin n → Matrix O I ℂ) :
    (coordMatrix A)ᴴ = coordMatrix (fun t => (A t)ᴴ) := by
  ext i j
  simp [coordMatrix, RCLike.star_def]

private theorem coord_sum [Fintype R] (m : ℕ) (A : R → Matrix I I ℂ) :
    (∑ z : Fin m → R, coordMatrix (fun t => A (z t))) = wordMatrix m (∑ r, A r) := by
  ext i j
  simp only [Matrix.sum_apply, coordMatrix, wordMatrix, Matrix.of_apply]
  exact (Fintype.prod_sum (fun t r => A r (i t) (j t))).symm

private theorem word_diag [DecidableEq I] (m : ℕ) (a : I → ℂ) :
    wordMatrix m (diagonal a) = diagonal (fun i => ∏ t, a (i t)) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [wordMatrix]
  rw [diagonal_apply_ne _ e]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp e
  exact Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne a ht)

theorem word_label [DecidableEq I] (n : ℕ) (a : I → ℝ) :
    wordMatrix n (labelState a) = labelState (wordLaw n a) := by
  simp [labelState, word_diag, wordLaw, Complex.ofReal_prod]

private theorem word_one [DecidableEq I] (m : ℕ) :
    wordMatrix m (1 : Matrix I I ℂ) = 1 := by
  simpa using word_diag m (fun _ : I => (1 : ℂ))

theorem channel_power [Fintype I] [DecidableEq I] [Fintype O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}
    (n : ℕ) (h : CommonChannel X Y U V) :
    CommonChannel (wordMatrix n X) (wordMatrix n Y) (wordMatrix n U) (wordMatrix n V) := by
  obtain ⟨R, _, K, hp, hu, hv⟩ := h
  have act (Z : Matrix I I ℂ) :
      (∑ z : Fin n → R, coordMatrix (fun t => K (z t)) * wordMatrix n Z *
        (coordMatrix (fun t => K (z t)))ᴴ) =
      wordMatrix n (∑ r, K r * Z * (K r)ᴴ) := by
    change (∑ z : Fin n → R, coordMatrix (fun t => K (z t)) *
      coordMatrix (fun _ : Fin n => Z) * (coordMatrix (fun t => K (z t)))ᴴ) = _
    simp only [coord_adj, coord_mul]
    exact coord_sum n (fun r => K r * Z * (K r)ᴴ)
  refine ⟨Fin n → R, inferInstance, fun z => coordMatrix (fun t => K (z t)), ?_, ?_, ?_⟩
  · simp only [coord_adj, coord_mul]
    rw [coord_sum n (fun r => (K r)ᴴ * K r), hp, word_one]
  · rw [act, hu]
  · rw [act, hv]

end QuantumFlags
