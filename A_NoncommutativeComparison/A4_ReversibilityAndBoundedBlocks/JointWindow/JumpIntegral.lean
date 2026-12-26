import CauchyDomain
import ArcSupport

noncomputable section
namespace LieMemory
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {d : ℕ} {K : Set ℝ} {Y : ℝ → Space d} {B : ℝ}

theorem signedData_off (ho : ∀ u ∉ K, Y u = 0)
    (t : BoundaryCircle) (ht : fourier 1 t ∉ arcSupport K) : signedData Y t = 0 := by
  have h (hr : (fourier 1 t).re ≠ 0) : Y (boundaryHeight (fourier 1 t)) = 0 :=
    ho _ fun hk => ht (arcSupport_of_height (circle_first_norm t) hr hk)
  unfold signedData
  split
  · rename_i he
    exact h he.ne'
  split
  · rename_i he
    rw [h he.ne, neg_zero]
  · rfl

theorem jump_kernel {t : BoundaryCircle} (ht : (fourier 1 t).re ≠ 0) :
    (1 - fourier (-1) t * I)⁻¹ - (1 - fourier (-1) t * (-I))⁻¹ =
      I / ((fourier 1 t).re : ℂ) := by
  let v := fourier (-1) t
  let r := ((fourier 1 t).re : ℂ)
  have hr : r ≠ 0 := ofReal_ne_zero.mpr ht
  have hv : v ≠ 0 := norm_pos_iff.mp (by
    rw [show ‖v‖ = 1 from Circle.norm_coe _]
    exact zero_lt_one)
  have hd : (1 - v * I) * (1 - v * (-I)) = 2 * r * v := by
    have he : fourier 1 t * v = 1 := by
      unfold v
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    have hs : fourier 1 t + v = 2 * r := by
      unfold v r
      rw [fourier_neg, add_conj, ofReal_mul, ofReal_ofNat]
    rw [← hs, add_mul, he]
    calc
      _ = 1 - v ^ 2 * I ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring
  have hn : (1 - v * I) * (1 - v * (-I)) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hv
  change (1 - v * I)⁻¹ - (1 - v * (-I))⁻¹ = I / r
  rw [inv_sub_inv (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    div_eq_div_iff hn hr, hd]
  ring

def jumpTerm (Y : ℝ → Space d) (t : BoundaryCircle) : Space d :=
  (1 - fourier (-1) t * I)⁻¹ • signedData Y t -
  (1 - fourier (-1) t * (-I))⁻¹ • signedData Y t

theorem jump_pair (Y : ℝ → Space d) {x : ℝ} (hx : x ∈ Ioo (-(1:ℝ)/4) (1/4)) :
    jumpTerm Y (x : BoundaryCircle) + jumpTerm Y (mirrorPoint (x : BoundaryCircle)) =
      I • ((1/2 : ℝ) • ((4 / jacCos x) • Y (rightArc x))) := by
  let t := (x : BoundaryCircle)
  have h : 0 < (fourier 1 t).re := arc_character_pos hx
  have hr : (fourier 1 (mirrorPoint t)).re = -(fourier 1 t).re := by
    rw [mirror_character, neg_re, conj_re]
  have hn : (fourier 1 (mirrorPoint t)).re ≠ 0 := by rw [hr]; exact neg_ne_zero.mpr h.ne'
  have hy : signedData Y t = Y (rightArc x) := by
    rw [signedData, ite_eq_left h]
    rfl
  change jumpTerm Y t + jumpTerm Y (mirrorPoint t) = _
  rw [jumpTerm, jumpTerm, ← sub_smul, ← sub_smul, jump_kernel h.ne',
    jump_kernel hn, signedData_mirror, hr, hy, ofReal_neg, div_neg, neg_smul,
    smul_neg, neg_neg, ← add_smul, ← Complex.coe_smul (4 / jacCos x),
    ← Complex.coe_smul (1/2 : ℝ), smul_smul, smul_smul]
  have he : (fourier 1 t).re = jacCos x := jacCos_re x
  rw [he]
  congr 1
  push_cast
  ring

theorem arc_unweighted (Y : ℝ → Space d) :
    (∫ x in Ioo (-(1:ℝ)/4) (1/4), (4 / jacCos x) • Y (rightArc x)) = ∫ u, Y u := by
  have h := arc_weighted_substitution (w := fun _ => 1)
    (h := fun x => 4 / jacCos x) (d := fun x => 4 / jacCos x)
    measurableSet_Ioo rightArc_bij rightArc_deriv
    (fun x hx => div_pos (by norm_num) (jacCos_pos x hx)) (fun _ _ => mul_one _) Y
  simpa only [one_smul] using h.2

theorem jump_integral (hk : IsCompact K) (hm : Measurable Y) (hb : ∀ u, ‖Y u‖ ≤ B)
    (ho : ∀ u ∉ K, Y u = 0) :
    cauchyField (signedData Y) I - cauchyField (signedData Y) (-I) =
      I • ((1/2 : ℝ) • ∫ u, Y u) := by
  have hi := (signedData_memLp hm hb).integrable (by simp)
  have hs := ae_of_all circleLaw (signedData_off ho)
  have h₁ := cauchyField_integrable hi (arcSupport_compact hk) hs (arcSupport_not_I K)
  have h₂ := cauchyField_integrable hi (arcSupport_compact hk) hs (arcSupport_not_neg_I K)
  have h : Integrable (jumpTerm Y) circleLaw := h₁.sub h₂
  rw [cauchyField, cauchyField, ← integral_sub h₁ h₂]
  change (∫ t, jumpTerm Y t ∂circleLaw) = _
  rw [circle_arc_fold h, ← arc_unweighted Y, ← integral_smul, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => jump_pair Y hx

end LieMemory
