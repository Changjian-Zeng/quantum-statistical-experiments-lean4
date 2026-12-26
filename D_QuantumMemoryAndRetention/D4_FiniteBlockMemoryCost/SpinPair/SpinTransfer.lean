import SpinRoots
import SpinCouple

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 2000000
variable {n m h i j k u v : ℕ} {a c s : ℝ}

def distanceBound (c s a : ℝ) :=
  3*variation c s a + 12*changeConstant c s a (margin c s a) +
    |log a| + |log (waveCeiling c s)|

theorem round_abs (n m t : ℕ) : |(rescale n m t:ℝ) - (m:ℝ)/n*t| ≤ 1 := by
  rw [abs_le]
  obtain ⟨x,y⟩ := rescale_fraction n m t
  constructor <;> linarith

theorem round_mono {m n i j : ℕ} (h : i ≤ j) : rescale n m i ≤ rescale n m j :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) (by positivity))

variable (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
include hc hs ha

theorem Track.constants (X : Track c s a h i j) :
    0 ≤ changeConstant c s a (margin c s a) ∧ 0 ≤ distanceBound c s a := by
  obtain ⟨_,l,_,p⟩ := Track.limits hc hs ha X
  have t := changeConstant_nonneg hc hs ha l
  exact ⟨t,by unfold distanceBound; positivity⟩

include hu
theorem Track.close (X : Track c s a h i j)
    (hhk : h ≤ 2*k) (hk : 0 < k) {t z : ℕ}
    (A : Step c s a h j t) (B : Step c s a k v z)
    (x : |(z:ℝ)/k-(t:ℝ)/h| ≤ 6/h) (y : |(v:ℝ)/k-(j:ℝ)/h| ≤ 6/h) :
    |atStep c s k v z - atStep c s h j t| ≤ distanceBound c s a/h := by
  obtain ⟨_,l,r,p⟩ := Track.limits hc hs ha X
  have b := (Track.constants hc hs ha X).1
  have hh := X.large
  have f := root_change hc hs hu ha l r B.unit A.unit B.lo A.lo B.gap A.gap B.eq A.eq
  have g := f.trans (mul_le_mul_of_nonneg_left (add_le_add x y) b)
  have m : variation c s a/k ≤ 2*(variation c s a/h) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ 2*k by exact_mod_cast hhk) p.le]
  have p₁ := abs_le.mp A.bound
  have p₂ := abs_le.mp (B.bound.trans m)
  have p₃ := abs_le.mp g
  have eq : distanceBound c s a/h =
      3*(variation c s a/h) + changeConstant c s a (margin c s a)*(6/h+6/h) +
      |log a|/h + |log (waveCeiling c s)|/h := by unfold distanceBound; ring
  rw [eq,abs_le]
  constructor <;> linarith only [p₁,p₂,p₃,
    show 0 ≤ |log a|/h by positivity,show 0 ≤ |log (waveCeiling c s)|/h by positivity]

theorem Track.coupled (hn : 0 < n) (hm : m ≤ n) (X : Track c s a h (i+u) j)
    (Y : Track c s a k (rescale n m i) (rescale n m j))
    (hhk : h ≤ 2*k) (bh : |(k:ℝ)-(m:ℝ)/n*h| ≤ 2) :
    |logSteps c s k (rescale n m j) (rescale n m i) - (m:ℝ)/n*logSteps c s h j i| ≤
      3*distanceBound c s a := by
  obtain ⟨b,b'⟩ := Track.constants hc hs ha X
  have hh := X.large
  have ih := X.edge
  have I : i ≤ h := by omega
  have ax (t : ℕ) (ht : t ≤ h) := axis_error hh Y.large ht hhk (round_abs n m t) bh
  have A (t : ℕ) (ht : t ≤ i) := Track.steps hc hs hu ha X t (by omega)
  apply scale_sum (x:=atStep c s h j) (y:=atStep c s k (rescale n m j)) hn hm hh I b'
  · intro t ht
    apply Track.close hc hs hu ha X (by omega) hh (A t ht.le) (A (t+1) ht)
    · rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · simp; positivity
  · intro t ht
    exact Track.close hc hs hu ha X hhk Y.large (A t ht.le)
      (Track.steps hc hs hu ha Y _ (round_mono ht.le)) (ax t (by omega)) (ax j X.side)
  · have r := A i le_rfl
    have o := log_le_log ha r.lo
    have e := log_le_log (ha.trans_le r.lo) r.hi
    have w := (Track.limits hc hs ha X).2.2.2
    have t := r.bound.trans (div_le_self w.le (by exact_mod_cast hh))
    rw [distanceBound,abs_le]
    constructor <;> linarith only [o,e,abs_le.mp t,w,b,
      (neg_abs_le (log a)),le_abs_self (log (waveCeiling c s)),abs_nonneg (log a),
      abs_nonneg (log (waveCeiling c s))]

end SpinLattice
