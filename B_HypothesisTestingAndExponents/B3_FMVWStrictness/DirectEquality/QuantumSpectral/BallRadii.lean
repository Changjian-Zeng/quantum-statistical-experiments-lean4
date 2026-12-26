import QuantumSpectral.ThickBall

/-! A common outer bound and inner perturbation radius for both matrix families. -/
namespace QuantumSpectral
open Matrix Set
open scoped Matrix.Norms.Frobenius

variable {m : ℕ}

theorem hull_norm {A : Set (Space m)} {M : ℝ} (hm : 0 ≤ M) (h : ∀ Z ∈ A, ‖Z‖ ≤ M)
    (Z : Space m) (hz : Z ∈ hull A) : ‖Z‖ ≤ (m : ℝ) * M := by
  have entry (i j : Fin m) : ‖Z i j‖ ≤ M :=
    hz _ (Poly.entry i j) M (fun X hx => (Matrix.norm_apply_le_frobenius_norm X i j).trans (h X hx))
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, M^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (entry i j) 2
    _ = _ := by simp; ring

private theorem invertible_bound {S : Set (Space m)} (hs : IsCompact S)
    (hu : ∀ P ∈ S, IsUnit P) : ∃ K : ℝ, ∀ P ∈ S, ‖P⁻¹‖ ≤ K := by
  have cont : ContinuousOn (fun P : Space m => P⁻¹) S := by
    intro P hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det P).mp (hu P hp)).ne_zero
  obtain ⟨K,hk⟩ := (hs.image_of_continuousOn cont).isBounded.exists_norm_le
  exact ⟨K,fun _ hp => hk _ (mem_image_of_mem _ hp)⟩

theorem uniform_radii {m : ℕ} {S R : Set (Space m)}
    (hs : IsCompact S) (hr : IsCompact R)
    (hu : ∀ P ∈ S, IsUnit P) (hv : ∀ Q ∈ R, IsUnit Q) :
    ∃ C : ℝ, 0 < C ∧
      (∀ Z ∈ hull ((⋃ P ∈ S, ballLeft P) ∪ (⋃ Q ∈ R, ballRight Q)), ‖Z‖ ≤ C) ∧
      ∀ a : ℝ, 0 < a → a < 1 →
        Thick (⋃ P ∈ S, ballLeft P) a {D | ‖D‖ ≤ (1-a)/C} ∧
        Thick (⋃ Q ∈ R, ballRight Q) a {D | ‖D‖ ≤ (1-a)/C} := by
  have compact := hs.union hr
  obtain ⟨M,hM⟩ := compact.isBounded.exists_norm_le
  obtain ⟨K,hK⟩ := invertible_bound compact (fun P hp => hp.elim (hu P) (hv P))
  let C := max 1 (max ((m : ℝ) * |M|) K)
  have pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have large : (m : ℝ) * |M| ≤ C := (le_max_left _ K).trans (le_max_right _ _)
  have bound (P : Space m) (h : P ∈ S ∪ R) : ‖P⁻¹‖ ≤ C :=
    (hK P h).trans ((le_max_right _ K).trans (le_max_right _ _))
  refine ⟨C,pos,?_,?_⟩
  · intro Z hz
    refine (hull_norm (abs_nonneg M) ?_ Z hz).trans large
    rintro W (left | right)
    · obtain ⟨P,hp,U,hU,rfl⟩ := mem_iUnion₂.mp left
      rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hU
      exact (norm_mul_le P U).trans ((mul_le_of_le_one_right (norm_nonneg P) hU).trans
        ((hM P (Or.inl hp)).trans (le_abs_self M)))
    · obtain ⟨Q,hq,U,hU,rfl⟩ := mem_iUnion₂.mp right
      rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hU
      exact (norm_mul_le U Q).trans ((mul_le_of_le_one_left (norm_nonneg Q) hU).trans
        ((hM Q (Or.inr hq)).trans (le_abs_self M)))
  intro a ha _
  have shrink (U V : Space m) (hU : sq U ≤ 1) (hV : ‖V‖ ≤ 1-a) :
      sq ((a : ℂ) • U + V) ≤ 1 := by
    rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hU ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    linarith only [mul_le_mul_of_nonneg_left hU ha.le, hV]
  have small (P D : Space m) (h : P ∈ S ∪ R) (hd : ‖D‖ ≤ (1-a)/C) :
      ‖P⁻¹‖ * ‖D‖ ≤ 1-a := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (bound P h) (norm_nonneg _)).trans
      ((le_div_iff₀ pos).mp hd)
  constructor
  · intro Z hz D hd
    obtain ⟨P,hp,U,hU,rfl⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨P,hp,_,shrink U (P⁻¹*D) hU
      ((norm_mul_le _ _).trans (small P D (Or.inl hp) hd)),?_⟩
    rw [Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_nonsing_inv_cancel_left P D ((Matrix.isUnit_iff_isUnit_det P).mp (hu P hp))]
  · intro Z hz D hd
    obtain ⟨Q,hq,U,hU,rfl⟩ := mem_iUnion₂.mp hz
    have b := small Q D (Or.inr hq) hd
    rw [mul_comm] at b
    refine mem_iUnion₂.mpr ⟨Q,hq,_,shrink U (D*Q⁻¹) hU ((norm_mul_le _ _).trans b),?_⟩
    rw [Matrix.add_mul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul_cancel_right Q D ((Matrix.isUnit_iff_isUnit_det Q).mp (hv Q hq))]

end QuantumSpectral
