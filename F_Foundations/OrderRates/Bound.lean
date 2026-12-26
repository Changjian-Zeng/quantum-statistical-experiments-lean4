import Joint
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
open Matrix Unitary Real
open scoped ComplexOrder ComplexConjugate
namespace QCert

def rowWt (W : Sq Bit) (i j : Bit) : ℝ := (W i j * conj (W i j)).re

theorem rowWt_nn (W : Sq Bit) (i j : Bit) : 0 ≤ rowWt W i j := by
  simp [rowWt, Complex.mul_re]
  nlinarith [sq_nonneg (W i j).re, sq_nonneg (W i j).im]

theorem rowWt_sum {W : Sq Bit} (hw : W * Wᴴ = 1) (i : Bit) :
    rowWt W i 0 + rowWt W i 1 = 1 := by
  have h := congrArg (fun M : Sq Bit => (M i i).re) hw
  simpa [rowWt, Matrix.mul_apply, Fin.sum_univ_two] using h

theorem rowWt_eval (W : Sq Bit) (d : Bit → ℝ) (i : Bit) :
    ((W * realDiag d * Wᴴ) i i).re = rowWt W i 0 * d 0 + rowWt W i 1 * d 1 := by
  rw [Matrix.mul_apply]
  simp only [realDiag, mul_diagonal, Fin.sum_univ_two]
  simp [rowWt,Complex.mul_re,Complex.mul_im]
  ring

theorem row_jensen {M : Sq Bit} (ha : M.PosDef) {t : ℝ} (ht : 1 < t) (i : Bit) :
    (M i i).re ^ t ≤ (mpow M t i i).re := by
  let W : Sq Bit := ha.1.eigenvectorUnitary
  have hw : W * Wᴴ = 1 := coe_mul_star_self ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  have h0 : (M i i).re = rowWt W i 0 * d 0 + rowWt W i 1 * d 1 :=
    (congrArg (fun Q : Sq Bit => (Q i i).re) (spec_eq ha.1)).trans (rowWt_eval _ _ _)
  rw [h0, mpow_eq ha.1, rowWt_eval]
  have h := (convexOn_rpow ht.le).2 (Set.mem_Ici.mpr (ha.eigenvalues_pos 0).le)
     (Set.mem_Ici.mpr (ha.eigenvalues_pos 1).le) (rowWt_nn W i 0) (rowWt_nn W i 1) (rowWt_sum hw i)
  simpa only [smul_eq_mul] using h

theorem bit_jensen {M : Sq Bit} (ha : M.PosDef) {t : ℝ} (ht : 1 < t) :
    (M 0 0).re ^ t + (M 1 1).re ^ t ≤ (mpow M t).trace.re := by
  simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re] using
    add_le_add (row_jensen ha ht 0) (row_jensen ha ht 1)

theorem kl_term {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (hne : p ≠ x) :
    p - x < p * log (p/x) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hp)
    (show x/p ≠ 1 from fun h => hne (((div_eq_one_iff_eq hp.ne').mp h).symm))
  rw [Real.log_div hx.ne' hp.ne'] at h
  have h' := mul_lt_mul_of_pos_left h hp
  have hz : p * (x/p) = x := by field_simp
  rw [mul_sub p (x/p) 1, hz, mul_one] at h'
  rw [Real.log_div hp.ne' hx.ne']
  linarith only [h']

theorem exp_term {p x t : ℝ} (hp : 0 < p) (hx : 0 < x) (ht : 1 < t) :
    p * exp ((t-1) * log (p/x)) = (x^((1-t)/(2*t)) * p * x^((1-t)/(2*t)))^t := by
  have ht0 : 0 < t := by linarith
  have hh := Real.rpow_pos_of_pos hx ((1-t)/(2*t))
  rw [Real.rpow_def_of_pos (mul_pos (mul_pos hh hp) hh),
      Real.log_mul (mul_pos hh hp).ne' hh.ne', Real.log_mul hh.ne' hp.ne',
      Real.log_rpow hx, Real.log_div hp.ne' hx.ne']
  calc
    _ = exp (log p + (t-1) * (log p - log x)) := by rw [exp_add, exp_log hp]
    _ = _ := by congr 1; field_simp; ring

theorem exp_pair {p q x y t : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (ht : 1 < t) (hs : p + q = 1) :
    exp ((p * log (p/x) + q * log (q/y)) * (t-1)) ≤
      (x^((1-t)/(2*t)) * p * x^((1-t)/(2*t)))^t +
      (y^((1-t)/(2*t)) * q * y^((1-t)/(2*t)))^t := by
  have h := convexOn_exp.2 (Set.mem_univ ((t-1) * log (p/x)))
    (Set.mem_univ ((t-1) * log (q/y))) hp.le hq.le hs
  simp only [smul_eq_mul] at h
  rw [exp_term hp hx ht, exp_term hq hy ht] at h
  rw [show (p * log (p/x) + q * log (q/y)) * (t-1) =
    p * ((t-1) * log (p/x)) + q * ((t-1) * log (q/y)) by ring]
  exact h

theorem sand_diag {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (M : Sq Bit) (t : ℝ) :
    ((sandMat M (two x y) t) 0 0).re = x^((1-t)/(2*t)) * (M 0 0).re * x^((1-t)/(2*t)) ∧
    ((sandMat M (two x y) t) 1 1).re = y^((1-t)/(2*t)) * (M 1 1).re * y^((1-t)/(2*t)) := by
  rw [sandMat, two_mpow hx hy, two, realDiag]
  simp only [mul_diagonal, diagonal_mul]
  simp [Complex.mul_re, Complex.mul_im]

theorem right_uniform : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 1 < t → d ≤ renyi rightR rightS t := by
  let p := (rightR 0 0).re
  let q := (rightR 1 1).re
  have hlo : 0 ≤ noise := by norm_num [noise]
  have hhi : noise ≤ 1 := by norm_num [noise]
  have h0 : p = (1-noise) * freq + noise * rare := by
    unfold p rightR
    rw [tilt00 hlo hhi]
    simp [Complex.mul_re]
  have h1 : q = (1-noise) * rare + noise * freq := by
    unfold q rightR
    rw [tilt11 hlo hhi]
    simp [Complex.mul_re]
  have hx : 0 < freq := by norm_num [freq,rare,noise]
  have hy : 0 < rare := by norm_num [rare,noise]
  have hp : 0 < p := by rw [h0]; norm_num [freq,rare,noise]
  have hq : 0 < q := by rw [h1]; norm_num [freq,rare,noise]
  have hsum : p+q = 1 := by rw [h0,h1]; norm_num [freq,rare,noise]
  have hn : p ≠ freq := by rw [h0]; norm_num [freq,rare,noise]
  have hn' : q ≠ rare := by rw [h1]; norm_num [freq,rare,noise]
  let d := p * log (p/freq) + q * log (q/rare)
  refine ⟨d, ?_, ?_⟩
  · unfold d
    have hf : freq + rare = 1 := by unfold freq; ring
    linarith only [kl_term hp hx hn, kl_term hq hy hn', hsum, hf]
  · intro t ht
    have hu := bit_jensen (sandMat_posDef rightR_valid.1 rightS_valid.1 t) ht
    obtain ⟨h₂,h₃⟩ := sand_diag hx hy rightR t
    unfold rightS at hu
    rw [h₂,h₃] at hu
    have he : exp (d*(t-1)) ≤ (sandTrace rightR rightS t).re :=
      (exp_pair hp hq hx hy ht hsum).trans hu
    unfold renyi
    apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
    have h := Real.log_le_log (exp_pos _) he
    rwa [Real.log_exp] at h

end QCert
#print axioms QCert.rowWt
#print axioms QCert.rowWt_nn
#print axioms QCert.rowWt_sum
#print axioms QCert.rowWt_eval
#print axioms QCert.row_jensen
#print axioms QCert.bit_jensen
#print axioms QCert.kl_term
#print axioms QCert.exp_term
#print axioms QCert.exp_pair
#print axioms QCert.sand_diag
#print axioms QCert.right_uniform
