import QuantumCommon.SharedWeight
import QuantumCommon.CommonCompare

/-! A single shared atom produces a geometric segment, vanishing
identically if either endpoint mass is zero. -/
noncomputable section
namespace QuantumCommon
open QCert

def edgeSeg (u v s : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then u * Real.exp (s * Real.log (v/u)) else 0

theorem edge_seg_min {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLeast (edgeSeg u v '' Set.Icc 0 1) (min u v) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    constructor
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simp [edgeSeg, min_eq_left hv]⟩
    · rintro _ ⟨s,_,rfl⟩
      simp [edgeSeg, min_eq_left hv]
  rcases hv.eq_or_lt with g | g
  · subst v
    constructor
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simp [edgeSeg, min_eq_right hu]⟩
    · rintro _ ⟨s,_,rfl⟩
      simp [edgeSeg, min_eq_right hu]
  have ee (s : ℝ) : edgeSeg u v s = u * Real.exp (s * Real.log (v/u)) :=
    ite_eq_left (And.intro h g)
  rcases le_total u v with hle | hle
  · rw [min_eq_left hle]
    constructor
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simp [ee]⟩
    · rintro _ ⟨s,hs,rfl⟩
      rw [ee]
      exact le_mul_of_one_le_right hu (Real.one_le_exp_iff.mpr
        (mul_nonneg hs.1 (Real.log_nonneg ((one_le_div h).mpr hle))))
  · rw [min_eq_right hle]
    have h1 : edgeSeg u v 1 = v := by
      rw [ee, one_mul, Real.exp_log (div_pos g h), mul_div_cancel₀ _ h.ne']
    refine ⟨⟨1, ⟨zero_le_one,le_rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    calc
      v = edgeSeg u v 1 := h1.symm
      _ ≤ _ := by
        rw [ee,ee]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right hs.2 (Real.log_nonpos (div_pos g h).le
            ((div_le_one h).mpr hle)))) hu

private theorem edge_pos_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x*y ↔ 0 < x ∧ 0 < y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rcases hy.eq_or_lt with g | g
  · simp [← g]
  exact iff_of_true (mul_pos h g) ⟨h,g⟩

theorem edge_seg_mul {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    edgeSeg u v s * edgeSeg a b s = edgeSeg (u*a) (v*b) s := by
  have e : 0 < u*a ∧ 0 < v*b ↔ (0 < u ∧ 0 < v) ∧ (0 < a ∧ 0 < b) := by
    rw [edge_pos_mul hu ha, edge_pos_mul hv hb]
    tauto
  simp only [edgeSeg,e]
  by_cases hi : 0 < u ∧ 0 < v
  · by_cases hj : 0 < a ∧ 0 < b
    · simp only [ite_eq_left (And.intro hi hj), ite_eq_left hi, ite_eq_left hj]
      rw [mul_div_mul_comm, Real.log_mul (div_pos hi.2 hi.1).ne' (div_pos hj.2 hj.1).ne',
        mul_add, Real.exp_add]
      ring
    · simp [hj]
  · simp [hi]

end QuantumCommon
