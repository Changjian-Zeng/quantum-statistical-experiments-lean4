import QuantumSpectral.ShearRows
import QuantumSpectral.WordEstimate
import QuantumSpectral.DominanceOrder

/-! Exact energy of a symmetric row as a weighted sum of squared coefficients. -/
noncomputable section
namespace QuantumSpectral
open Matrix Finset ZeroInterDuality
open scoped MatrixOrder ComplexOrder ComplexConjugate

def rowTest {m : ℕ} (v : Fin m → ℂ) : Space m := vecMulVec (star v) (star (star v))

theorem gram_row_test {m : ℕ} (X : Space m) (v : Fin m → ℂ) :
    expectation (X * Xᴴ) (rowTest v) = ∑ i, ‖(v ᵥ* X) i‖^2 := by
  rw [expectation, rowTest, Matrix.mul_vecMulVec, trace_vecMulVec, star_star,
    dotProduct_comm, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

theorem row_test_unit {m : ℕ} (v : Fin m → ℂ) :
    expectation 1 (rowTest v) = ∑ i, ‖v i‖^2 := by
  simpa using gram_row_test (1 : Space m) v

variable {n D : ℕ}

theorem row_unit_lower (n D : ℕ) {q : ℕ → ℂ} (h : q 0 = 1) :
    1 ≤ expectation 1 (rowTest (shearRow n D q)) := by
  rw [row_test_unit]
  have b := single_le_sum (f:= fun i => ‖shearRow n D q i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (subsetWord n ∅))
  simpa only [shear_row_entry, card_empty, Nat.zero_le, ↓reduceIte, h,
    Nat.choose_zero_right, Nat.cast_one, div_one, norm_one, one_pow] using b

theorem rowJet_zero (q : ℕ → ℂ) (z : ℂ) {l : ℕ} (h : D < l) :
    rowJet D l q z = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have hjl := (Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt h
  rw [Nat.choose_eq_zero_of_lt hjl, Nat.cast_zero, mul_zero, zero_mul]

theorem shear_row_energy (hd : D ≤ n) (q : ℕ → ℂ) (z : Circle) :
    expectation (matTensorPow (shearFamily z) n) (rowTest (shearRow n D q)) =
      ∑ l ∈ range (D+1), ‖rowJet D l q z‖^2 / n.choose l := by
  rw [shearFamily, word_mul, ← word_adj, gram_row_test, subset_sum]
  refine Eq.trans ?_ (sum_subset (s₁ := range (D+1)) (s₂ := range (n+1))
    (f := fun l => ‖rowJet D l q z‖^2 / (n.choose l : ℝ))
    (range_mono (Nat.succ_le_succ hd)) ?_).symm
  · refine sum_congr rfl fun l hl => ?_
    have hp : 0 < (n.choose l : ℝ) :=
      by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hl))
    calc
      _ = ∑ _s ∈ powersetCard l (univ : Finset (Fin n)),
          ‖rowJet D l q z / (n.choose l : ℂ)‖^2 := by
        refine sum_congr rfl fun s hs => ?_
        rw [shear_row_mul hd, (mem_powersetCard.mp hs).2]
      _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
          nsmul_eq_mul, norm_div, Complex.norm_natCast, div_pow]
        field_simp
  · intro l _ h
    have hdl : D < l := Nat.lt_of_not_ge fun hle => h (mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [rowJet_zero q z hdl, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]

end QuantumSpectral
