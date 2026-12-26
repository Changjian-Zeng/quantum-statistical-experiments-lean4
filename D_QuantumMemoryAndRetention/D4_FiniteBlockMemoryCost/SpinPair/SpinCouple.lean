import SpinSum
import SpinRecurrence

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 1100000

def changeConstant (c s a ε : ℝ) := (1/(s*c)+1/a)/ε/a

theorem changeConstant_nonneg {c s a ε : ℝ}
    (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (he : 0 < ε) :
    0 ≤ changeConstant c s a ε := by
  unfold changeConstant
  positivity

theorem drift_change {c s t z y w : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) :
    waveDrift c s z w - waveDrift c s t y ≤ (|t-z|+|y-w|)/(s*c) := by
  rw [waveDrift,waveDrift,← sub_div]
  apply div_le_div_of_nonneg_right _ (mul_pos hs hc).le
  have e : |s^2-c^2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [sq_nonneg c,sq_nonneg s])
  have h : (s^2-c^2)*(t-z) ≤ |t-z| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) e
  linarith only [h,le_abs_self (y-w)]

theorem axis_variation {t z : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    t*(1-t)-z*(1-z) ≤ |t-z| := by
  have h : |1-t-z| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2,hz.1,hz.2])
  rw [show t*(1-t)-z*(1-z) = (1-t-z)*(t-z) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem ordered_change {c s t z y w a ε X Y : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : a ≤ X) (hxy : X ≤ Y) (gx : t*(1-t) ≤ (1-ε)*X^2)
    (rx : X = waveDrift c s t y - t*(1-t)/X)
    (ry : Y = waveDrift c s z w - z*(1-z)/Y) :
    |log X - log Y| ≤ changeConstant c s a ε * (|t-z|+|y-w|) := by
  have xp := ha.trans_le hx
  have yp := xp.trans_le hxy
  have u : t*(1-t)/(X*Y) ≤ 1-ε := by
    rw [div_le_iff₀ (mul_pos xp yp)]
    apply gx.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy xp.le) (sub_nonneg.mpr he')
  have v : (t*(1-t)-z*(1-z))/Y ≤ (|t-z|+|y-w|)/a := by
    apply (div_le_div_of_nonneg_right ((axis_variation ht hz).trans
      (le_add_of_nonneg_right (abs_nonneg (y-w)))) yp.le).trans
    exact div_le_div_of_nonneg_left (by positivity) ha (hx.trans hxy)
  have eq : t*(1-t)/X - z*(1-z)/Y =
      t*(1-t)/(X*Y)*(Y-X) + (t*(1-t)-z*(1-z))/Y := by field_simp; ring
  have e : Y-X ≤ ((1/(s*c)+1/a)/ε)*(|t-z|+|y-w|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
    linarith only [rx,ry,eq,drift_change (t:=t) (z:=z) (y:=y) (w:=w) hc hs hu,
      v,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hxy)]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (log_le_log xp hxy)),
    ← log_div yp.ne' xp.ne',changeConstant,div_mul_eq_mul_div]
  apply (log_le_sub_one_of_pos (div_pos yp xp)).trans
  rw [show Y/X - 1 = (Y-X)/X by rw [sub_div,div_self xp.ne']]
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha hx).trans
    (div_le_div_of_nonneg_right e ha.le)

theorem root_change {c s t z y w a ε X Y : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hx : a ≤ X) (hy : a ≤ Y)
    (gx : t*(1-t) ≤ (1-ε)*X^2) (gy : z*(1-z) ≤ (1-ε)*Y^2)
    (rx : X = waveDrift c s t y - t*(1-t)/X)
    (ry : Y = waveDrift c s z w - z*(1-z)/Y) :
    |log X - log Y| ≤ changeConstant c s a ε * (|t-z|+|y-w|) := by
  rcases le_total X Y with l|r
  · exact ordered_change hc hs hu ha he he' ht hz hx l gx rx ry
  · rw [abs_sub_comm (log X),abs_sub_comm t,abs_sub_comm y]
    exact ordered_change hc hs hu ha he he' hz ht hy r gy ry rx

theorem axis_error {h k i j : ℕ} {a : ℝ} (hh : 0 < h) (hk : 0 < k) (hi : i ≤ h)
    (hhk : h ≤ 2*k) (bi : |(j:ℝ)-a*i| ≤ 1) (bh : |(k:ℝ)-a*h| ≤ 2) :
    |(j:ℝ)/k - (i:ℝ)/h| ≤ 6/h := by
  have hp : 0 < (h:ℝ) := by positivity
  have kp : 0 < (k:ℝ) := by positivity
  have u : (i:ℝ)/h ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hi)
  have r : (h:ℝ) ≤ 2*k := by exact_mod_cast hhk
  have f : |((k:ℝ)-a*h)*((i:ℝ)/h)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)/h)]
    exact (mul_le_of_le_one_right (abs_nonneg _) u).trans bh
  have e : (j:ℝ)/k - (i:ℝ)/h =
      ((j:ℝ)-a*i-((k:ℝ)-a*h)*((i:ℝ)/h))/k := by field_simp; ring
  rw [e,abs_div,abs_of_pos kp]
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add bi f)) kp.le).trans
  rw [div_le_div_iff₀ kp hp]
  linarith

end SpinLattice
