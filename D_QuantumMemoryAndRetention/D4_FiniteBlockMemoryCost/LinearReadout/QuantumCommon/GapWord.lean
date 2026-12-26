import QuantumCommon.GapSource

/-! The physical tensor powers of a common vector decomposition. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {E : Type} {n : ℕ}

/-- The product vector associated with a word of labels. -/
def gapWord (v : E → E → ℂ) (x r : Fin n → E) : ℂ := ∏ j, v (x j) (r j)

def gapWordWeight (w : E → ℝ) (x : Fin n → E) : ℝ := ∏ j, w (x j)

def gapWordSlope (z : E → ℝ) (x : Fin n → E) : ℝ := ∑ j, z (x j)

variable {v : E → E → ℂ} {w z : E → ℝ} {P Q : Matrix E E ℂ}

theorem gap_word_pos (hw : ∀ i, 0 < w i) (x : Fin n → E) :
    0 < gapWordWeight w x := Finset.prod_pos fun _ _ => hw _

variable [Fintype E]

theorem gap_word_unit (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) (x : Fin n → E) :
    ∑ t, ‖gapWord v x t‖ ^ 2 = 1 := by
  have h := Fintype.prod_sum (fun j t => ‖v (x j) t‖ ^ 2)
  simpa only [gapWord, norm_prod, Finset.prod_pow, hv, Finset.prod_const_one] using h.symm

theorem gap_word_first (hP : P = ∑ i, (w i : ℂ) • vecProj (v i)) (n : ℕ) :
    tensorPowerMat P n = ∑ x : Fin n → E, (gapWordWeight w x : ℂ) • vecProj (gapWord v x) := by
  ext r t
  rw [hP]
  simp only [tensorPowerMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecProj_apply, gapWordWeight, gapWord, RCLike.star_def, map_prod, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun j i =>
    (w i : ℂ) * (v i (r j) * star (v i (t j))))

theorem gap_word_second
    (hQ : Q = ∑ i, ((w i * Real.exp (z i) : ℝ) : ℂ) • vecProj (v i)) (n : ℕ) :
    tensorPowerMat Q n = ∑ x : Fin n → E,
      ((gapWordWeight w x * Real.exp (gapWordSlope z x) : ℝ) : ℂ) • vecProj (gapWord v x) := by
  simpa only [gapWordWeight, gapWordSlope, Finset.prod_mul_distrib, Real.exp_sum] using
    gap_word_first (w := fun i => w i * Real.exp (z i)) hQ n

/-- The tilted total is multiplicative even for an empty word. -/
theorem gap_word_sum (w z : E → ℝ) (s : ℝ) (n : ℕ) :
    ∑ x : Fin n → E, gapWordWeight w x * Real.exp (s * gapWordSlope z x) =
      (∑ i, w i * Real.exp (s * z i)) ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (i : E) => w i * Real.exp (s * z i))
  simpa only [gapWordWeight, gapWordSlope, Finset.mul_sum, Real.exp_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm

end QuantumCommon
