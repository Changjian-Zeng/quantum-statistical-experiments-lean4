import QuantumCommon.Weight

/-! Only letters with positive weight in both laws contribute to the
overlap. The value assigned to their missing likelihood ratios is one. -/
noncomputable section
namespace QuantumCommon
open QCert
variable {I : Type} {a b u : I → ℝ}

def sharedWeight (u a b : I → ℝ) (i : I) :=
  if 0 < a i ∧ 0 < b i then u i * a i else 0

def sharedRatio (a b : I → ℝ) (i : I) :=
  if 0 < a i ∧ 0 < b i then b i / a i else 1

theorem sharedWeight_nonneg (hu : ∀ i, 0 ≤ u i) (a b : I → ℝ) :
    ∀ i, 0 ≤ sharedWeight u a b i := by
  intro i
  unfold sharedWeight
  split
  · rename_i h
    exact mul_nonneg (hu i) h.1.le
  · exact le_rfl

theorem sharedRatio_pos (a b : I → ℝ) : ∀ i, 0 < sharedRatio a b i := by
  intro i
  unfold sharedRatio
  split
  · rename_i h
    exact div_pos h.2 h.1
  · exact zero_lt_one

theorem weight_nn (ha : ∀ i, 0 ≤ a i) (n : ℕ) : ∀ x, 0 ≤ wordWeight a n x := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih => exact fun x => mul_nonneg (ha x.1) (ih x.2)

private theorem mul_positive_pair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < s*t ↔ 0 < s ∧ 0 < t := by
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne hs (fun e => by rw [← e,zero_mul] at h; exact lt_irrefl _ h),
      lt_of_le_of_ne ht (fun e => by rw [← e,mul_zero] at h; exact lt_irrefl _ h)⟩
  · exact fun h => mul_pos h.1 h.2

theorem shared_letter_product (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (u : I → ℝ) (n : ℕ) (x : IxPow I n) :
    wordWeight (sharedWeight u a b) n x =
      sharedWeight (wordWeight u n) (wordWeight a n) (wordWeight b n) x := by
  induction n with
  | zero =>
            change (1:ℝ) = if 0 < (1:ℝ) ∧ 0 < (1:ℝ) then (1:ℝ)*1 else 0
            norm_num
  | succ n ih =>
    change I × IxPow I n at x
    change sharedWeight u a b x.1 * wordWeight (sharedWeight u a b) n x.2 =
      if 0 < a x.1 * wordWeight a n x.2 ∧ 0 < b x.1 * wordWeight b n x.2
      then (u x.1 * wordWeight u n x.2) * (a x.1 * wordWeight a n x.2) else 0
    rw [ih]
    simp only [mul_positive_pair (ha x.1) (weight_nn ha n x.2),
      mul_positive_pair (hb x.1) (weight_nn hb n x.2)]
    unfold sharedWeight
    split_ifs <;> first | tauto | ring

theorem shared_flip (u a b : I → ℝ) :
    (fun i => sharedWeight u a b i * sharedRatio a b i) = sharedWeight u b a := by
  funext i
  unfold sharedWeight sharedRatio
  by_cases h : 0 < a i ∧ 0 < b i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (And.symm h),mul_assoc,mul_div_cancel₀ _ h.1.ne']
  · rw [ite_eq_right h, zero_mul,ite_eq_right (mt And.symm h)]

theorem letter_product_mul (a b : I → ℝ) (n : ℕ) (x : IxPow I n) :
    wordWeight (fun i => a i * b i) n x = wordWeight a n x * wordWeight b n x := by
  induction n with
  | zero => exact (one_mul _).symm
  | succ n ih =>
    change I × IxPow I n at x
    change (a x.1 * b x.1) * wordWeight (fun i => a i * b i) n x.2 =
      (a x.1 * wordWeight a n x.2) * (b x.1 * wordWeight b n x.2)
    rw [ih]; ring

theorem shared_overlap_eq [Fintype I] (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    overlap (sharedWeight u a b) (sharedRatio a b) n =
      ∑ x, wordWeight u n x * min (wordWeight a n x) (wordWeight b n x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_min_of_nonneg _ _ (weight_nn (sharedWeight_nonneg hu a b) n x), mul_one,
    ← letter_product_mul, shared_flip, shared_letter_product ha hb, shared_letter_product hb ha]
  have A := weight_nn ha n x
  have B := weight_nn hb n x
  unfold sharedWeight
  rcases A.eq_or_lt with h | h
  · rw [← h]; simp [min_eq_left B]
  rcases B.eq_or_lt with g | g
  · rw [← g]; simp [min_eq_right A]
  rw [ite_eq_left ⟨h,g⟩,ite_eq_left ⟨g,h⟩, mul_min_of_nonneg _ _ (weight_nn hu n x)]

end QuantumCommon
