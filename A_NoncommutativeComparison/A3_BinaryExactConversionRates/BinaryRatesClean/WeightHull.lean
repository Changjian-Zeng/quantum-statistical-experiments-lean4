import VectorConclusion
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace TargetForms
set_option maxHeartbeats 1000000

theorem weight_hull {I : Type} [Fintype I] [Nonempty I] (S : Set (I → ℝ))
    (z : (0 : I → ℝ) ∈ S) (a : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (K : ℝ)
    (p : ∀ x ∈ S, ∃ i, K ≤ x i) : ∀ x ∈ convexHull ℝ S, ∃ i, 0 ≤ x i := by
  let U : Set (I → ℝ) :=
    {x | ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ y ∈ S, ∀ i, y i ≤ t * x i + C}
  have sub : S ⊆ U := by
    intro x hx
    have mul (n : ℕ) : n • x ∈ S := by
      induction n with
      | zero => simpa using z
      | succ n ih => rw [succ_nsmul]; exact a _ ih _ hx
    obtain ⟨j,hj⟩ := Finite.exists_max fun i => |x i|
    refine ⟨|x j|, fun t ht => ⟨_,mul ⌊t⌋₊, fun i => ?_⟩⟩
    rw [Pi.smul_apply, nsmul_eq_mul]
    rcases le_total 0 (x i) with hi|hi
    · exact (mul_le_mul_of_nonneg_right (Nat.floor_le ht) hi).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · have h := mul_le_mul_of_nonpos_right (Nat.lt_floor_add_one t).le hi
      linarith only [h, (neg_le_abs (x i)).trans (hj i)]
  have cv : Convex ℝ U := by
    rintro x ⟨C,hC⟩ y ⟨D,hD⟩ r s hr hs _
    refine ⟨C+D, fun t ht => ?_⟩
    obtain ⟨u,hu,lu⟩ := hC (t*r) (mul_nonneg ht hr)
    obtain ⟨v,hv,lv⟩ := hD (t*s) (mul_nonneg ht hs)
    refine ⟨_,a _ hu _ hv, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [lu i,lv i]
  intro x hx
  obtain ⟨C,hC⟩ := convexHull_min sub cv hx
  obtain ⟨i,hi⟩ := Finite.exists_max x
  refine ⟨i, le_of_not_gt fun hn => ?_⟩
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((C-K) / (-x i)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  obtain ⟨y,hy,ly⟩ := hC t h₁.le
  obtain ⟨j,hj⟩ := p y hy
  have e := (div_lt_iff₀ (neg_pos.mpr hn)).mp h₂
  linarith only [e,hj,ly j,mul_le_mul_of_nonneg_left (hi j) h₁.le]

end TargetForms
#print axioms TargetForms.weight_hull
