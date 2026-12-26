import QuantumSpectral.PathSpace
import Mathlib.Analysis.Matrix.Normed

/-! Uniform perturbations of contracted matrix balls over compact invertible families. -/
namespace QuantumSpectral
open Matrix Set
open scoped Matrix.Norms.Frobenius Topology ComplexConjugate

variable {m : ℕ} {S : Set (Space m)} {a : ℝ}

theorem frobenius_square (U : Space m) : sq U = ‖U‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [sq, trace, diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.re_sum,
    Complex.normSq_eq_norm_sq, Real.rpow_two]
  rw [Finset.sum_comm]

private theorem perturbation (hs : IsCompact S) (hu : ∀ P ∈ S, IsUnit P)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ W ∈ 𝓝 (0 : Space m), ∀ P ∈ S, ∀ U : Space m, sq U ≤ 1 → ∀ D ∈ W,
      sq ((a : ℂ) • U + P⁻¹ * D) ≤ 1 ∧ sq ((a : ℂ) • U + D * P⁻¹) ≤ 1 := by
  have cont : ContinuousOn (fun P : Space m => P⁻¹) S := by
    intro P hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det P).mp (hu P hp)).ne_zero
  obtain ⟨C,hc⟩ := (hs.image_of_continuousOn cont).isBounded.exists_norm_le
  let W := {D : Space m | C * ‖D‖ < 1-a}
  have openW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have mem : (0 : Space m) ∈ W := by
    change C * ‖(0 : Space m)‖ < 1-a
    rw [norm_zero,mul_zero]
    exact sub_pos.mpr ha'
  refine ⟨W,openW.mem_nhds mem,?_⟩
  intro P hp U hU D hd
  rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hU
  have small : ‖P⁻¹‖ * ‖D‖ ≤ 1-a := by
    exact (mul_le_mul_of_nonneg_right (hc _ (mem_image_of_mem _ hp)) (norm_nonneg D)).trans
      (le_of_lt hd)
  have add (V : Space m) (hV : ‖V‖ ≤ 1-a) : sq ((a : ℂ) • U + V) ≤ 1 := by
    rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    linarith only [mul_le_mul_of_nonneg_left hU ha.le, hV]
  refine ⟨add _ ((norm_mul_le _ _).trans small), add _ ((norm_mul_le _ _).trans ?_)⟩
  rwa [mul_comm]

theorem thick_left (hs : IsCompact S) (hu : ∀ P ∈ S, IsUnit P)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ W ∈ 𝓝 (0 : Space m), Thick (⋃ P ∈ S, ballLeft P) a W := by
  obtain ⟨W,hw,h⟩ := perturbation hs hu ha ha'
  refine ⟨W,hw,?_⟩
  intro Z hz D hd
  obtain ⟨P,hp,U,hU,rfl⟩ := mem_iUnion₂.mp hz
  refine mem_iUnion₂.mpr ⟨P,hp,_,(h P hp U hU D hd).1,?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_nonsing_inv_cancel_left P D ((Matrix.isUnit_iff_isUnit_det P).mp (hu P hp))]

theorem thick_right (hs : IsCompact S) (hu : ∀ P ∈ S, IsUnit P)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ W ∈ 𝓝 (0 : Space m), Thick (⋃ P ∈ S, ballRight P) a W := by
  obtain ⟨W,hw,h⟩ := perturbation hs hu ha ha'
  refine ⟨W,hw,?_⟩
  intro Z hz D hd
  obtain ⟨P,hp,U,hU,rfl⟩ := mem_iUnion₂.mp hz
  refine mem_iUnion₂.mpr ⟨P,hp,_,(h P hp U hU D hd).2,?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul_cancel_right P D ((Matrix.isUnit_iff_isUnit_det P).mp (hu P hp))]

end QuantumSpectral
