import Cases
import Moment
import Diag

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

variable {x y h t : ℝ}

theorem chord_at (hx : 0 < x) (hy : 0 < y) (hs : x+y=1) (hh : 0 ≤ h) (hu : h ≤ 1)
    (ht : 0 < t) :
    let q := (sandTrace (tilt x y h) (two x y) t).re
    let c := (1-h) + h * (sandTrace (two y x) (two x y) t).re
    (1 < t → q ≤ c) ∧ (t < 1 → c ≤ q) := by
  have d := two_pos hx hy
  have a := sandMat_posDef (rot_pos hh hu d) d t
  have b := sandMat_posDef d d t
  have c := sandMat_posDef (two_pos hy hx) d t
  have ab := det_sand (tilt_det hh hu x y) (two x y) t
  have cb := det_sand (two_det x y) (two x y) t
  have e := trace_mix hx hy hh hu t
  have u : (mpow (sandMat (two x y) (two x y) t) t).trace.re = 1 := by
    change (sandTrace (two x y) (two x y) t).re = 1
    rw [sandTrace_self d ht,two_trace]
    simpa using hs
  constructor
  · intro hi
    have m := moment_high a b c ab cb e hh hu hi
    rw [u,mul_one] at m
    exact m
  · intro lo
    have m := moment_low a b c ab cb e hh hu ht lo
    rw [u,mul_one] at m
    exact m

theorem two_strict (hy : 0 < y) (hl : y < x) (hs : x+y=1) (hh : 0 < h) (hu : h ≤ 1)
    (ht : 0 < t) :
    (1 < t → 1 < (sandTrace (tilt x y h) (two x y) t).re) ∧
    (t < 1 → (sandTrace (tilt x y h) (two x y) t).re < 1) := by
  have hx := hy.trans hl
  have d := two_pos hx hy
  have a := sandMat_posDef (rot_pos hh.le hu d) d t
  have b := sandMat_posDef d d t
  have ab := det_sand (tilt_det hh.le hu x y) (two x y) t
  have e := gap_tilt hx hy hh.le hu t
  have u : (sandTrace (two x y) (two x y) t).re = 1 := by
    rw [sandTrace_self d ht,two_trace]
    simpa using hs
  have v := mul_pos hh (sub_pos.mpr hl)
  let p := (1-t)/(2*t)
  have xp := Real.rpow_pos_of_pos hx p
  have yp := Real.rpow_pos_of_pos hy p
  constructor
  · intro hi
    have l : p < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have f : (x^p)^2 < (y^p)^2 :=
      pow_lt_pow_left₀ (Real.rpow_lt_rpow_of_neg hy hl l) xp.le (by decide)
    rw [← u]
    exact moment_strict b a ab.symm (sub_pos.mp (e.symm ▸ mul_pos v (sub_pos.mpr f))) ht
  · intro lo
    have l : 0 < p := div_pos (by linarith) (by positivity)
    have f : (y^p)^2 < (x^p)^2 :=
      pow_lt_pow_left₀ (Real.rpow_lt_rpow hy.le hl l) yp.le (by decide)
    rw [← u]
    exact moment_strict a b ab (sub_neg.mp (e.symm ▸ mul_neg_of_pos_of_neg v (sub_neg.mpr f))) ht

end QCert

#print axioms QCert.chord_at
#print axioms QCert.two_strict
