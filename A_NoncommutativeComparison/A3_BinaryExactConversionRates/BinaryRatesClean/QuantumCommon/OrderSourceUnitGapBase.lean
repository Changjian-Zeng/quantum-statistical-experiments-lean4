import QuantumCommon.OrderSourceUnit
import QuantumCommon.MaskCoin

/-! A two-point family witnesses an arbitrarily large multiplicative
gap between the profile upper test and operational achievability. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {p c u : ℝ}

private theorem gap_exp (hp : p ∈ Set.Ioo (0:ℝ) 1) (z : ℝ) :
    exp (p*z) ≤ p * exp z + (1-p) := by
  have h (u : ℝ) : (u-p*z+1) * exp (p*z) ≤ exp u := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u-p*z)) (exp_pos (p*z)).le
    rwa [← Real.exp_add,sub_add_cancel] at hh
  have h₁ := mul_le_mul_of_nonneg_left (h z) hp.1.le
  have h₂ := mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hp.2.le)
  rw [Real.exp_zero] at h₂
  linarith only [h₁,h₂]

theorem unit_gap_y (hp : p ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    c^p ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨Real.rpow_pos_of_pos hc.1 _,?_⟩
  rw [Real.rpow_def_of_pos hc.1, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc.1.le hc.2.le) hp.1.le

theorem unit_gap_profile (hp : p ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    edgeSeg 1 (c^p) s ≤ commonProfile (bernState p) (bernState (p*c)) s := by
  have hpc := mul_pos hp.1 hc.1
  have hpc' := mul_le_of_le_one_right hp.1.le hc.2.le
  have hq := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr (hpc'.trans_lt hp.2)
  have hy := unit_gap_y hp hc
  rw [bern_profile ⟨hp.1.le,hp.2.le⟩ ⟨hpc.le,hpc'.trans hp.2.le⟩ hs]
  simp only [edgeSeg,ite_eq_left (And.intro zero_lt_one hy.1),
    ite_eq_left (And.intro hp.1 hpc),ite_eq_left (And.intro hq hq'),div_one,
    Real.log_rpow hc.1,one_mul,mul_div_cancel_left₀ _ hp.1.ne',mul_left_comm s p]
  apply (gap_exp hp (s*log c)).trans
  apply add_le_add le_rfl
  apply le_mul_of_one_le_right hq.le
  exact Real.one_le_exp_iff.mpr (mul_nonneg hs.1 (Real.log_nonneg
    ((one_le_div hq).mpr (sub_le_sub_left hpc' 1))))

theorem unit_gap_order (hp : p ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (u : ℝ) : (bernState (p*c) - (u:ℂ) • bernState p).PosSemidef ↔ u ≤ c := by
  rw [bernState,bernState,← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
  have e (i : Fin 2) :
      (0:ℂ) ≤ ((bernLaw (p*c) i:ℂ) - (u:ℂ) * (bernLaw p i:ℂ)) ↔
        u * bernLaw p i ≤ bernLaw (p*c) i := by
    rw [sub_nonneg,← Complex.ofReal_mul]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    have h' := (e 0).mp (h 0)
    change u*p ≤ p*c at h'
    rw [mul_comm p c] at h'
    exact le_of_mul_le_mul_right h' hp.1
  · intro h i
    apply (e i).mpr
    fin_cases i
    · change u*p ≤ p*c
      rw [mul_comm p c]
      exact mul_le_mul_of_nonneg_right h hp.1.le
    · change u*(1-p) ≤ 1-p*c
      have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hp.2.le)
      linarith only [hh,hc.2]

end QuantumCommon
