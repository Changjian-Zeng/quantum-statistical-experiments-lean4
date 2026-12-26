import Tables

noncomputable section
namespace RatioCorners
open Real Finset

theorem exp_envelope {δ : ℝ} (d : 0 ≤ δ) (s : δ ≤ 1/4) :
    1 - 4*δ ≤ exp (-(2*δ)) ∧ exp (2*δ) ≤ 1 + 4*δ := by
  have lo := add_one_le_exp (-(2*δ))
  refine ⟨by linarith, ?_⟩
  have pos : 0 < 1 + 4*δ := by linarith
  have v : 1 ≤ (1 + 4*δ) * exp (-(2*δ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo pos.le)
    nlinarith
  rw [exp_neg, ← div_eq_mul_inv] at v
  simpa using (le_div_iff₀ (exp_pos _)).mp v

theorem exponent_compare {A B α β δ : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ea : |log A - α| ≤ δ) (eb : |log B - β| ≤ δ) :
    exp (-(2*δ)) * exp (β-α) ≤ B / A ∧
    B / A ≤ exp (2*δ) * exp (β-α) := by
  rw [← show exp (log B - log A) = B / A by rw [exp_sub,exp_log ha,exp_log hb]]
  rw [← exp_add, ← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith [abs_le.mp ea,abs_le.mp eb]

variable {D : Type} [Fintype D] {μ B β : D → ℝ} {A α δ k : ℝ}

theorem weighted_compare (hw : ∀ i, 0 ≤ μ i) (ha : 0 < A)
    (ea : |log A - α| ≤ δ) (hb : ∀ i, 0 < μ i → 0 < B i)
    (eb : ∀ i, 0 < μ i → |log (B i) - β i| ≤ δ) :
    exp (-(2*δ)) * (∑ i, μ i * exp (β i-α)) ≤ (∑ i, μ i * B i) / A ∧
    (∑ i, μ i * B i) / A ≤ exp (2*δ) * (∑ i, μ i * exp (β i-α)) := by
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rcases (hw i).eq_or_lt with h|h
    · simp [← h]
    rw [mul_left_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (exponent_compare ha (hb i h) ea (eb i h)).1 (hw i)
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  rw [mul_div_assoc, mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exponent_compare ha (hb i h) ea (eb i h)).2 (hw i)

theorem reciprocal {P T : ℝ} (hp : 0 < P) (hd : 0 ≤ δ) (hs : δ ≤ 1/4)
    (lo : exp (-(2*δ)) * P ≤ T) (hi : T ≤ exp (2*δ) * P) :
    0 < T⁻¹ ∧ |T⁻¹ - P⁻¹| ≤ 4*δ * P⁻¹ := by
  have ht := (mul_pos (exp_pos _) hp).trans_le lo
  have u := inv_anti₀ (mul_pos (exp_pos _) hp) lo
  have l := inv_anti₀ ht hi
  rw [mul_inv, ← exp_neg, neg_neg] at u
  rw [mul_inv, ← exp_neg] at l
  obtain ⟨le,ue⟩ := exp_envelope hd hs
  have h1 := (mul_le_mul_of_nonneg_right le (inv_pos.mpr hp).le).trans l
  have h2 := u.trans (mul_le_mul_of_nonneg_right ue (inv_pos.mpr hp).le)
  exact ⟨inv_pos.mpr ht, abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩⟩

theorem vertex (hw : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (ha : 0 < A) (ea : |log A - α| ≤ δ) (hb : ∀ i, 0 < μ i → 0 < B i)
    (eb : ∀ i, 0 < μ i → |log (B i) - β i| ≤ δ)
    (hs : δ ≤ 1/4) (gap : ∀ i, 0 < μ i → k + 2*δ ≤ β i - α) :
    let R := A / (∑ i, μ i * B i)
    let P := (∑ i, μ i * exp (β i-α))⁻¹
    0 < R ∧ R ≤ exp (-k) ∧ |R-P| ≤ 4*δ * P := by
  have bound : exp (k+2*δ) ≤ ∑ i, μ i * exp (β i-α) := by
    calc
      _ = ∑ i, μ i * exp (k+2*δ) := by rw [← sum_mul, mass,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rcases (hw i).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (gap i h)) (hw i)
  obtain ⟨lo,hi⟩ := weighted_compare hw ha ea hb eb
  have g := (mul_le_mul_of_nonneg_left bound (exp_pos (-(2*δ))).le).trans lo
  rw [← exp_add,show -(2*δ)+(k+2*δ) = k by ring] at g
  have q := inv_anti₀ (exp_pos k) g
  have val := reciprocal ((exp_pos _).trans_le bound) ((abs_nonneg _).trans ea) hs lo hi
  rw [inv_div,← exp_neg] at q
  rw [inv_div] at val
  exact ⟨val.1,q,val.2⟩

end RatioCorners
