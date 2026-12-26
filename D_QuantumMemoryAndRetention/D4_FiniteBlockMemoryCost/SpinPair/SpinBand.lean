import SpinRootControl

noncomputable section
namespace SpinLattice
open Real Set
set_option maxHeartbeats 700000

variable {c s x y a : ℝ}

theorem band_monotone (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hx : 0 ≤ x) (hb : x ≤ s^2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) x) :
    (s*sqrt (1-x)-c*sqrt x)^2 ≤ (s*sqrt (1-t)-c*sqrt t)^2 := by
  have one : x ≤ 1 := hb.trans (by nlinarith only [sq_nonneg c,hu])
  have low : c*sqrt x ≤ s*sqrt (1-x) := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ c*sqrt x) (by positivity : 0 ≤ s*sqrt (1-x))).mp
    rw [mul_pow,mul_pow,sq_sqrt hx,sq_sqrt (sub_nonneg.mpr one)]
    linarith only [hb,congrArg (fun v : ℝ => v*x) hu]
  exact pow_le_pow_left₀ (sub_nonneg.mpr low)
    (sub_le_sub (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left ht.2 1)) hs.le)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.2) hc.le)) 2

theorem band_drift (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hx : 0 ≤ x) (hb : x ≤ s^2)
    (gap : y + a*s*c ≤ (s*sqrt (1-x)-c*sqrt x)^2)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) x) :
    a + 2*(sqrt t * sqrt (1-t)) ≤ waveDrift c s t y := by
  have one : t ≤ 1 := ht.2.trans (hb.trans (by nlinarith only [sq_nonneg c,hu]))
  have h := gap.trans (band_monotone hc hs hu hx hb ht)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt (sub_nonneg.mpr one),sq_sqrt ht.1] at h
  rw [waveDrift,le_div_iff₀ (mul_pos hs hc)]
  linarith only [h]

theorem band_gap (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hx : 0 ≤ x) (hb : x ≤ s^2) (ha : 0 < a)
    (gap : y + a*s*c ≤ (s*sqrt (1-x)-c*sqrt x)^2)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) :
    0 ≤ waveDrift c s t y ∧ a^2 ≤ (waveDrift c s t y)^2 - 4*t*(1-t) := by
  have one : t ≤ 1 := ht.2.trans (hb.trans (by nlinarith only [sq_nonneg c,hu]))
  have h := band_drift hc hs hu hx hb gap ht
  have p : 0 ≤ 2*(sqrt t * sqrt (1-t)) := by positivity
  have b := pow_le_pow_left₀ (add_nonneg ha.le p) h 2
  rw [add_sq,mul_pow (2:ℝ),mul_pow,sq_sqrt ht.1,sq_sqrt (sub_nonneg.mpr one)] at b
  exact ⟨(add_nonneg ha.le p).trans h,by linarith only [b,mul_nonneg ha.le p]⟩

end SpinLattice

#print axioms SpinLattice.band_monotone
#print axioms SpinLattice.band_drift
#print axioms SpinLattice.band_gap
