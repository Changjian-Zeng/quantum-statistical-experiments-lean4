import JointPowerBound

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped ComplexOrder MatrixOrder
open ZeroInterDuality (matPosRpow isPSD_matPosRpow)

variable {d : ℕ} {P Q : Mat (Fin d)} {v : Fin d → ℂ} {a b s : ℝ}

variable {w z C η K : ℝ} {n : ℕ}

theorem weighted_common_power (hp : P.PosSemidef) (hq : Q.PosSemidef) (hv : v ≠ 0)
    (e : P *ᵥ v = (a : ℂ) • v) (f : Q *ᵥ v = (b : ℂ) • v)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < w*a) (hb : 0 < z*b) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    (w*a) ^ s * (z*b) ^ (1-s) ≤ firstPower P Q s := by
  have u := pos_of_mul_pos_right ha hw.1
  have t := pos_of_mul_pos_right hb hz.1
  refine le_trans ?_ (common_power_le hp hq hv e f u t s)
  exact mul_le_mul (Real.rpow_le_rpow ha.le (mul_le_of_le_one_left u.le hw.2) hs.1.le)
    (Real.rpow_le_rpow hb.le (mul_le_of_le_one_left t.le hz.2) (sub_nonneg.mpr hs.2.le))
    (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg u.le _)

theorem one_sided_level (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hk : (1-s)/s ≤ K) (hη : 0 ≤ η)
    (ha : 0 < a) (hb : exp (-(C+η)*(n:ℝ)) ≤ b)
    (h : a^s * b^(1-s) ≤ exp (-C*(n:ℝ))) :
    a ≤ exp (-(C-K*η)*(n:ℝ)) := by
  have t : 0 < b := (exp_pos _).trans_le hb
  rw [← Real.log_le_log_iff (mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos t _)) (exp_pos _),
    log_mul (rpow_pos_of_pos ha _).ne' (rpow_pos_of_pos t _).ne',log_rpow ha,log_rpow t,
    log_exp] at h
  rw [← Real.log_le_log_iff (exp_pos _) t, log_exp] at hb
  rw [← Real.log_le_log_iff ha (exp_pos _),log_exp]
  apply le_of_mul_le_mul_left _ hs.1
  have r := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs.1).mp hk)
    (mul_nonneg hη (Nat.cast_nonneg n))
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2.le)]

theorem two_levels (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hK : max ((1-s)/s) (s/(1-s)) ≤ K) (hη : 0 ≤ η)
    (ha : exp (-(C+η)*(n:ℝ)) ≤ a) (hb : exp (-(C+η)*(n:ℝ)) ≤ b)
    (h : a^s * b^(1-s) ≤ exp (-C*(n:ℝ))) :
    a ≤ exp (-(C-K*η)*(n:ℝ)) ∧ b ≤ exp (-(C-K*η)*(n:ℝ)) := by
  obtain ⟨l,r⟩ := max_le_iff.mp hK
  exact ⟨one_sided_level hs l hη ((exp_pos _).trans_le ha) hb h,
    one_sided_level (s := 1-s) ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
      (by simpa using r) hη ((exp_pos _).trans_le hb) ha (by simpa [mul_comm] using h)⟩

theorem retained_level_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (hv : v ≠ 0)
    (e : P *ᵥ v = (a : ℂ) • v) (f : Q *ᵥ v = (b : ℂ) • v)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ha : exp (-(C+η)*(n:ℝ)) ≤ w*a) (hb : exp (-(C+η)*(n:ℝ)) ≤ z*b)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hK : max ((1-s)/s) (s/(1-s)) ≤ K)
    (hη : 0 ≤ η) (h : firstPower P Q s ≤ exp (-C*(n:ℝ))) :
    w*a ≤ exp (-(C-K*η)*(n:ℝ)) ∧ z*b ≤ exp (-(C-K*η)*(n:ℝ)) :=
  two_levels hs hK hη ha hb ((weighted_common_power hp hq hv e f hw hz
    ((exp_pos _).trans_le ha) ((exp_pos _).trans_le hb) hs).trans h)

end MultipleDecisions
