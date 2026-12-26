import QuantumCommon.SpinGrowth

/-! The largest feasible ratio for a single step of the coefficient recurrence. -/
noncomputable section
namespace QuantumCommon

private theorem upper_quadratic {A B C x : ℝ} (hA : 0 < A)
    (hx : A*x^2 + C ≤ B*x) :
    let R := (B + Real.sqrt (B^2 - 4*A*C))/(2*A)
    0 ≤ B^2 - 4*A*C ∧ A*R^2 + C = B*R ∧ ∀ t, A*t^2 + C ≤ B*t → t ≤ R := by
  have hd (t : ℝ) (ht : A*t^2 + C ≤ B*t) : (2*A*t-B)^2 ≤ B^2 - 4*A*C := by
    linarith only [mul_le_mul_of_nonneg_left ht hA.le]
  have hn := (sq_nonneg _).trans (hd x hx)
  have hs := Real.sq_sqrt hn
  refine ⟨hn, ?_, fun t ht => ?_⟩
  · generalize Real.sqrt (B^2 - 4*A*C) = z at hs ⊢
    field_simp
    linarith only [hs]
  rw [le_div_iff₀ (by positivity : 0 < 2*A)]
  linarith only [Real.le_sqrt_of_sq_le (hd t ht)]

def spinRoot (c s : ℝ) (h j i : ℕ) : ℝ :=
  let A := c*s*((h : ℝ) - i)
  let B := (h : ℝ)*s^2 - j - (s^2-c^2)*i
  let C := c*s*i
  (B + Real.sqrt (B^2 - 4*A*C))/(2*A)

variable {c s r : ℝ} {h j i : ℕ}

theorem spin_root_max (hc : 0 < c) (hs : 0 < s) (hi : i < h)
    (he : spinBarrier c s h j i r) :
    spinBarrier c s h j i (spinRoot c s h j i) ∧
      ∀ t, spinBarrier c s h j i t → t ≤ spinRoot c s h j i := by
  have hd : 0 < (h : ℝ) - i := sub_pos.mpr (by exact_mod_cast hi)
  unfold spinBarrier at he ⊢
  simp only [mul_add, ← mul_assoc] at he ⊢
  have hh := upper_quadratic (A := c*s*((h : ℝ) - i)) (x := r)
    (B := (h : ℝ)*s^2 - j - (s^2-c^2)*i) (C := c*s*i) (by positivity) he
  exact ⟨hh.2.1.le, hh.2.2⟩

theorem spin_root_cap (hc : 0 < c) (hs : 0 < s) (hi : i < h)
    (hg : c^2*i ≤ s^2*((h : ℝ) - i)) (he : spinBarrier c s h j i r) :
    c*r ≤ s := by
  by_contra! hr
  have hd : 0 < (h : ℝ) - i := sub_pos.mpr (by exact_mod_cast hi)
  have h₁ : 0 < r := pos_of_mul_pos_right (hs.trans hr) hc.le
  have h₂ : 0 < s*((h : ℝ)-i)*r - c*i := by
    apply pos_of_mul_pos_right _ hc.le
    linarith only [hg, mul_lt_mul_of_pos_left hr (mul_pos hs hd)]
  unfold spinBarrier at he
  linarith only [he, mul_pos (sub_pos.mpr hr) h₂, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h₁.le]

end QuantumCommon
