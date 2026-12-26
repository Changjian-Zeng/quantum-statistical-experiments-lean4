import BlockDiagMemory.Basic

/-! Product laws for diagonal experiments. The pointwise bounds include
the zero-length word, vanishing letters and an attained zero ratio. -/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {ι : Type}

/-- The mass of a word under the product law. -/
def law (x : ι → ℝ) (n : ℕ) (w : Fin n → ι) := ∏ t, x (w t)

/-- The physical tensor power of a diagonal state is diagonal on words. -/
theorem law_diag [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (n : ℕ) :
    tensorPowerMat (diagonal (fun i => (x i : ℂ))) n =
      diagonal (fun w => (law x n w : ℂ)) := by
  ext u v
  rw [tensorPowerMat_apply]
  by_cases huv : u = v
  · subst v
    simp [law]
  · rw [diagonal_apply_ne _ huv]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem law_nonneg (x : ι → ℝ) (n : ℕ) (hx : ∀ i, 0 ≤ x i) :
    ∀ w, 0 ≤ law x n w :=
  fun w => Finset.prod_nonneg fun t _ => hx (w t)

theorem law_sum [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (n : ℕ) (sx : ∑ i, x i = 1) :
    ∑ w, law x n w = 1 := by
  have he := Fintype.prod_sum (fun (_ : Fin n) (i : ι) => x i)
  simpa only [law, sx, Finset.prod_const_one] using he.symm

/-- Proportionality is needed only on the support of the first law. -/
theorem law_prop (x z : ι → ℝ) (s : ℝ) (n : ℕ)
    (h : ∀ i, x i ≠ 0 → z i = s * x i) :
    ∀ w, law x n w ≠ 0 → law z n w = s^n * law x n w := by
  intro w hw
  calc
    law z n w = ∏ t, s * x (w t) := by
      apply Finset.prod_congr rfl
      intro t ht
      exact h _ (fun hz => hw (Finset.prod_eq_zero ht hz))
    _ = s^n * law x n w := by simp [Finset.prod_mul_distrib, law]

/-- A sharp one-letter domination bound is sharp for each tensor length.
The forward implication uses a constant word over an attaining letter. -/
theorem law_ratio (p q : ι → ℝ) (t r : ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t) (_hr : 0 ≤ r)
    (h : ∀ i, p i ≤ r * q i) (eq : ∃ i, 0 < q i ∧ p i = r * q i) :
    (∀ w, t * law p m w ≤ law q m w) ↔ t * r^m ≤ 1 := by
  -- The sign convention on the ratio is explicit in the interface.
  -- The proof only needs domination and attainment on a positive letter.
  constructor
  · intro hall
    obtain ⟨i, hi, he⟩ := eq
    have hc := hall (fun _ => i)
    simp only [law, Finset.prod_const, Finset.card_univ, Fintype.card_fin, he, mul_pow] at hc
    apply (le_of_mul_le_mul_right _ (pow_pos hi m))
    rwa [one_mul, mul_assoc]
  · intro hb w
    have hl : law p m w ≤ r^m * law q m w := by
      calc
        law p m w ≤ ∏ j, r * q (w j) :=
          Finset.prod_le_prod₀ (fun j _ => hp (w j)) (fun j _ => h (w j))
        _ = r^m * law q m w := by simp [Finset.prod_mul_distrib, law]
    calc
      _ ≤ t * (r^m * law q m w) := mul_le_mul_of_nonneg_left hl ht
      _ = (t * r^m) * law q m w := (mul_assoc _ _ _).symm
      _ ≤ 1 * law q m w := mul_le_mul_of_nonneg_right hb (law_nonneg _ m hq w)
      _ = _ := one_mul _

end QuantumCommon
