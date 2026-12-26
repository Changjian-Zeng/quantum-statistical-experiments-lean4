import QuantumCommon.OrderSourceReal
import QuantumCommon.EdgeOpenScalar

/-! At any matched real slope the order tests reduce to the minimum
of one tilted profile. The equivalence includes both endpoints. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y t r : ℝ}

theorem real_test_point (hx : 0 < x) (hy : 0 < y) (he : log (x/y) = r*t)
    (s : ℝ) : edgeSeg x y s = x / exp (s*t)^r := by
  have e : log (y/x) = -(r*t) := by
    rw [← he,log_div hy.ne' hx.ne',log_div hx.ne' hy.ne']
    ring
  rw [edgeSeg,ite_eq_left ⟨hx,hy⟩,e,Real.rpow_def_of_pos (exp_pos _),
    Real.log_exp,mul_neg,exp_neg,div_eq_mul_inv,mul_assoc s t r,mul_comm t r]

theorem real_test_le (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) :
    x ≤ commonRoot A (tiltRow B t)^r ↔
      ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ≤ commonProfile A B s ^ r := by
  have h := profile_scaled_min ha.1 hb.1 t
  have e (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      edgeSeg x y s ≤ commonProfile A B s ^ r ↔ x ≤ (exp (s*t) * commonProfile A B s)^r := by
    rw [real_test_point hx.1 hy.1 he,div_le_iff₀ (Real.rpow_pos_of_pos (exp_pos _) r),
      Real.mul_rpow (exp_pos _).le (profile_nn ha.1 hb.1 _ hs),mul_comm]
  constructor
  · intro hxR s hs
    exact (e s hs).mpr (hxR.trans (Real.rpow_le_rpow
      (psd_root_nn ha.1 (tiltRow_psd hb.1 t)) (h.2 ⟨s,hs,rfl⟩) hr.le))
  · intro hh
    obtain ⟨s,hs,heq⟩ := h.1
    rw [← heq]
    exact (e s hs).mp (hh s hs)

theorem real_test_lt (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) :
    x < commonRoot A (tiltRow B t)^r ↔
      ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s < commonProfile A B s ^ r := by
  have h := profile_scaled_min ha.1 hb.1 t
  have e (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      edgeSeg x y s < commonProfile A B s ^ r ↔ x < (exp (s*t) * commonProfile A B s)^r := by
    rw [real_test_point hx.1 hy.1 he,div_lt_iff₀ (Real.rpow_pos_of_pos (exp_pos _) r),
      Real.mul_rpow (exp_pos _).le (profile_nn ha.1 hb.1 _ hs),mul_comm]
  constructor
  · intro hxR s hs
    exact (e s hs).mpr (hxR.trans_le (Real.rpow_le_rpow
      (psd_root_nn ha.1 (tiltRow_psd hb.1 t)) (h.2 ⟨s,hs,rfl⟩) hr.le))
  · intro hh
    obtain ⟨s,hs,heq⟩ := h.1
    rw [← heq]
    exact (e s hs).mp (hh s hs)

end QuantumCommon
