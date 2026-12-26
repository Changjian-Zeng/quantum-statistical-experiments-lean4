import QuantumCommon.WinMomentBase

/-! Integer rounding and signed power inequalities for the interval of moments. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert

set_option maxHeartbeats 800000

theorem winMoment_shift {c : ℝ} (hc : 1 ≤ c) :
    ∃ p : ℕ, 8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c := by
  obtain ⟨n,hl,hr⟩ := exists_nat_pow_near (show 1 ≤ 8*c by linarith)
    (show (1:ℝ) < 2 by norm_num)
  rcases hl.eq_or_lt with he | h
  · exact ⟨n,he.ge, by linarith⟩
  · exact ⟨n+1,hr.le, by rw [pow_succ]; linarith⟩

theorem winMoment_floor (p : ℕ) {x : ℝ} (hx : 0 < x ∧ x ≤ 1) :
    ∃ a : ℕ, 2^a * ((2:ℝ)^p)⁻¹ ≤ x⁻¹ ∧ (2:ℝ)^p / 2 * x⁻¹ ≤ 2^a := by
  have h : 1 ≤ (2:ℝ)^p * x⁻¹ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      ((one_le_inv₀ hx.1).mpr hx.2)
  obtain ⟨a,ha,hb⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at hb
  refine ⟨a,?_,by linarith only [hb]⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm x⁻¹]
  exact ha

theorem winMoment_ceil {c y : ℝ} {p : ℕ} (hc : 1 ≤ c) (hp : 8*c ≤ (2:ℝ)^p)
    (hy : 0 < y ∧ y ≤ 1) :
    ∃ b : ℕ, ((2:ℝ)^p*y)⁻¹ ≤ 2^b * ((2:ℝ)^p)⁻¹ ∧
      (2:ℝ)^(b+1) ≤ (2:ℝ)^p / 2 * (c⁻¹ * y⁻¹) := by
  have hc' : 0 < c := by linarith
  have h : 1 ≤ y⁻¹ := (one_le_inv₀ hy.1).mpr hy.2
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
  refine ⟨n+1,?_,?_⟩
  · rw [mul_inv, mul_comm _ y⁻¹]
    exact mul_le_mul_of_nonneg_right hu.le (by positivity)
  · have h₁ : 4 ≤ (2:ℝ)^p / 2 * c⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc']
      linarith only [hp]
    rw [← mul_assoc, pow_succ, pow_succ]
    exact (show (2:ℝ)^n * 2 * 2 ≤ 4*y⁻¹ by linarith only [hn]).trans
      (mul_le_mul_of_nonneg_right h₁ (by linarith))

theorem winMoment_exp {z : ℝ} (hl : 1/2 ≤ z) (hu : z ≤ 2) :
    ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ (2:ℝ)^s = z := by
  have hc : Continuous (fun s : ℝ => (2:ℝ)^s) := by fun_prop
  have hz : z ∈ Set.Icc ((2:ℝ)^(-1:ℝ)) ((2:ℝ)^(1:ℝ)) := by
    rw [Real.rpow_neg_one, ← one_div, Real.rpow_one]
    exact ⟨hl,hu⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hz
  exact ⟨s,hs.1,hs.2,he⟩

theorem winMoment_sign {s : ℝ} (hs : s ≠ 0) :
    0 < s⁻¹ * ((2:ℝ)^s-1) := by
  rcases lt_or_gt_of_ne hs with h | h
  · have h' := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) h
    rw [Real.rpow_zero] at h'
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h) (sub_neg.mpr h')
  · have h' := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) h
    rw [Real.rpow_zero] at h'
    exact mul_pos (inv_pos.mpr h) (sub_pos.mpr h')

theorem winMoment_signed {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (s : ℝ) :
    s⁻¹ * x^s ≤ s⁻¹ * y^s := by
  rcases le_total s 0 with hs | hs
  · exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx h hs)
      (inv_nonpos.mpr hs)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h hs) (inv_nonneg.mpr hs)

theorem winMoment_pow (s : ℝ) (n : ℕ) : ((2:ℝ)^n)^s = ((2:ℝ)^s)^n := by
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    mul_comm (n:ℝ)]

theorem winMoment_lower {x d : ℝ} {a : ℕ} (hd : 0 < d) (hx : 0 < x)
    (ha : d*x⁻¹ ≤ 2^a) (s : ℝ) :
    s⁻¹ * (d^s * x^(-s)) ≤ s⁻¹ * ((2:ℝ)^s)^a := by
  have h := winMoment_signed (by positivity) ha s
  rwa [Real.mul_rpow hd.le (by positivity), Real.inv_rpow hx.le, winMoment_pow,
    ← Real.rpow_neg hx.le] at h

theorem winMoment_upper {y c d : ℝ} {b : ℕ} (hd : 0 < d) (hc : 0 < c) (hy : 0 < y)
    (hb : (2:ℝ)^(b+1) ≤ d*(c⁻¹*y⁻¹)) (s : ℝ) :
    s⁻¹ * ((2:ℝ)^s)^(b+1) ≤ s⁻¹ * (d^s * (c^(-s) * y^(-s))) := by
  have h := winMoment_signed (by positivity) hb s
  rwa [winMoment_pow, Real.mul_rpow hd.le (by positivity),
    Real.mul_rpow (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hy.le), Real.inv_rpow hc.le,
    Real.inv_rpow hy.le, ← Real.rpow_neg hc.le, ← Real.rpow_neg hy.le] at h

end QuantumCommon
