import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality in the overlap bound for two families of isometric columns. -/
namespace QuantumFlags
open Matrix

private theorem square_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem square_difference (p q : ℂ) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (star p * q).re := by
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- The squared distance and the loss due to contraction are both nonnegative.
A unit overlap forces both to vanish separately at every coordinate. -/
theorem overlap_rigid {I : Type*} [Fintype I] (p q t : I → ℂ)
    (hp : ∑ i, ‖p i‖ ^ 2 = 1) (hq : ∑ i, ‖q i‖ ^ 2 = 1)
    (ht : ∀ i, ‖t i‖ ≤ 1) (cross : ∑ i, star (p i) * (t i * q i) = 1) :
    ∀ i, p i = t i * q i ∧ (‖t i‖ < 1 → p i = 0 ∧ q i = 0) := by
  let d (i : I) := ‖p i - t i * q i‖ ^ 2
  let e (i : I) := (1 - ‖t i‖ ^ 2) * ‖q i‖ ^ 2
  have hd (i) : 0 ≤ d i := sq_nonneg _
  have he (i) : 0 ≤ e i := mul_nonneg
    (by nlinarith [ht i, norm_nonneg (t i)]) (sq_nonneg _)
  have identity (i) : d i + e i =
      ‖p i‖ ^ 2 + ‖q i‖ ^ 2 - 2 * (star (p i) * (t i * q i)).re := by
    unfold d e
    rw [square_difference, norm_mul]
    ring
  have total : ∑ i, (d i + e i) = 0 := by
    simp_rw [identity]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq, ← Finset.mul_sum,
      ← Complex.re_sum, cross, Complex.one_re]
    ring
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (hd j) (he j))).mp total i (Finset.mem_univ i)
  have zd : d i = 0 := by linarith only [hz, he i, hd i]
  have ze : e i = 0 := by linarith only [hz, he i, hd i]
  have h : p i = t i * q i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp zd))
  refine ⟨h, fun lt => ?_⟩
  have pos : 0 < 1 - ‖t i‖ ^ 2 := by nlinarith [norm_nonneg (t i)]
  have zq : q i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ze).resolve_left pos.ne'))
  exact ⟨by rw [h, zq, mul_zero], zq⟩

/-- Read one diagonal entry of the completeness relation. -/
private theorem column_mass {I O J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [Fintype J] [Fintype R] (p : J → R → Matrix O I ℂ)
    (hp : ∑ k, ∑ r, (p k r)ᴴ * p k r = 1) (i : I) :
    ∑ a : J × R × O, ‖p a.1 a.2.1 a.2.2 i‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix I I ℂ => (M i i).re) hp
  simpa only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
    square_re, Complex.one_re] using h

/-- A common phase relates the two families at each surviving label.
Strictly contracting labels contribute no operators to either family. -/
theorem column_rigid {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [Fintype J] [Fintype R] (p q : J → R → Matrix O I ℂ) (t : J → ℂ)
    (hp : ∑ k, ∑ r, (p k r)ᴴ * p k r = 1)
    (hq : ∑ k, ∑ r, (q k r)ᴴ * q k r = 1)
    (ht : ∀ k, ‖t k‖ ≤ 1)
    (cross : ∑ k, ∑ r, t k • ((p k r)ᴴ * q k r) = 1) :
    ∀ k r, p k r = t k • q k r ∧ (‖t k‖ < 1 → p k r = 0 ∧ q k r = 0) := by
  have entry (i : I) := overlap_rigid
    (fun a : J × R × O => p a.1 a.2.1 a.2.2 i)
    (fun a => q a.1 a.2.1 a.2.2 i) (fun a => t a.1)
    (column_mass p hp i) (column_mass q hq i) (fun a => ht a.1) (by
      have h := congrArg (fun M : Matrix I I ℂ => M i i) cross
      simpa only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Finset.mul_sum, mul_left_comm] using h)
  intro k r
  refine ⟨Matrix.ext fun o i => (entry i (k,r,o)).1, fun lt => ?_⟩
  exact ⟨Matrix.ext fun o i => ((entry i (k,r,o)).2 lt).1,
    Matrix.ext fun o i => ((entry i (k,r,o)).2 lt).2⟩

end QuantumFlags
