import QuantumSpectral.FiniteLower
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Filter Set ZeroInterDuality

variable {I J : Type}
def repeated (X : I → Space m) (n : ℕ) (i : I) : Space (m^n) := matTensorPow (X i) n

theorem scale_plus (x y : ℝ) (n : ℕ) : scale (x+y) n = scale x n * scale y n := by
  rw [scale,scale,scale,mul_add,Real.exp_add]

theorem scale_weaken {x y z : ℝ} {n : ℕ} (h : x ≤ y) (hz : scale y n * z ≤ 1) :
    scale x n * z ≤ 1 := by
  have l : scale x n ≤ scale y n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))
  exact (le_div_iff₀' (scale_pos x n)).mp
    (((le_div_iff₀' (scale_pos y n)).mpr hz).trans
      (one_div_le_one_div_of_le (scale_pos x n) l))

theorem scale_shift {d u x ε : ℝ} {n : ℕ} (h : d+ε ≤ u) (hx : scale u n * x ≤ 1) :
    scale d n * x ≤ scale (-ε) n := by
  have a := scale_weaken h hx
  apply (mul_le_mul_iff_right₀ (scale_pos ε n)).mp
  rw [← mul_assoc, ← scale_plus, ← scale_plus,add_neg_cancel,add_comm ε d]
  simpa [show scale 0 n = 1 by simp [scale]] using a

theorem Occ.frequent {o : Bool} {p : ℕ → Prop} (h : Occ o p) : ∃ᶠ n in atTop, p n := by
  cases o
  · exact Filter.Eventually.frequently h
  · exact h

theorem scaled_rows (X : I → Space m) (Y : J → Space m) {o : Bool} {d r : ℝ}
    (h : possible (repeated X) (repeated Y) o d r) :
    ∃ ε : ℝ, 0 < ε ∧ Occ o (fun n =>
      Allows (blockRows (range X) d n) (blockRows (range Y) r n) (2 * scale (-ε) n)) := by
  obtain ⟨T,ht,u,hu,v,hv,l,b⟩ := h
  let ε := min (u-d) (v-r)
  have he : 0 < ε := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  have le : d+ε ≤ u := by linarith [show ε ≤ u-d from min_le_left _ _]
  have re : r+ε ≤ v := by linarith [show ε ≤ v-r from min_le_right _ _]
  refine ⟨ε,he,(l.and_eventually b).mono ?_⟩
  intro n hn
  refine ⟨T n,ht n,?_⟩
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩
  simp only [risk,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,two_mul]
  exact add_le_add (scale_shift le (hn.1 i)) (scale_shift re (hn.2 j))

theorem fixed_rate_gap {t ε : ℝ} (_he : 0 < ε) (ht : Real.exp (-ε/4) < t)
    (N : ℕ) : ∀ᶠ n : ℕ in atTop,
      (2*N+2)*Real.sqrt (2*scale (-ε) n) < (Real.exp (-ε/4)*t)^n := by
  have pos := Real.exp_pos (-ε/4)
  have gt : 1 < t / Real.exp (-ε/4) := (one_lt_div pos).mpr ht
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt gt).eventually
    (eventually_gt_atTop ((2*(N:ℝ)+2)*Real.sqrt 2))] with n hn
  have e : scale (-ε) n = ((Real.exp (-ε/4))^n)^2 * ((Real.exp (-ε/4))^n)^2 := by
    rw [scale,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),e, Real.sqrt_mul_self (sq_nonneg _),
    ← mul_assoc,mul_pow]
  rw [div_pow] at hn
  have q := (lt_div_iff₀ (pow_pos pos n)).mp hn
  rw [pow_two,← mul_assoc,mul_comm ((Real.exp (-ε/4))^n) (t^n)]
  exact mul_lt_mul_of_pos_right q (pow_pos pos _)

end QuantumSpectral
