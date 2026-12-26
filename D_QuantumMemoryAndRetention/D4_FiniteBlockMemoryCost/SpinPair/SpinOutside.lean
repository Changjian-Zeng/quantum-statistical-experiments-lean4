import SpinTransfer
import SpinBand
import SpinBox

noncomputable section
namespace SpinLattice
open Real Set QuantumCommon SpinGrouped
set_option maxHeartbeats 1900000

def shrunk (n m b : ℕ) := m-2*rescale n m b
def regularSize (c s a : ℝ) (h : ℕ) :=
  (tubeConstant a (waveLip c s a) (margin c s a) + waveLip c s a) * (1/(h:ℝ))
    ≤ margin c s a/2*a

structure Band (c s a β : ℝ) (n m h k i j u : ℕ) : Prop where
  large : 0 < h
  size : regularSize c s a h
  other : regularSize c s a k
  edge : ((i+u:ℕ):ℝ)/h ≤ s^2
  angle : let x := ((i+u:ℕ):ℝ)/h
          (j:ℝ)/h+a*s*c ≤ (s*sqrt (1-x)-c*sqrt x)^2
  length : 3*β*n ≤ (u:ℝ)*growthRate (margin c s a)
  step : 1/(h:ℝ) ≤ margin c s a/2*a^2
  accuracy : tubeConstant a (waveLip c s a) (margin c s a)/h ≤ margin c s a/8*a

variable {n m b h k i j u : ℕ} {a β c s C : ℝ}

theorem shrink_height (hm : 0 < m) (hmn : m ≤ n) (hb : 2*b ≤ n)
    (hh : h = n-2*b) (hk : k = shrunk n m b) :
    (m:ℝ)/n*h ≤ k ∧ |(k:ℝ)-(m:ℝ)/n*h| ≤ 2 ∧ k ≤ n := by
  have hn := hm.trans_le hmn
  have r := rescale_fraction n m b
  have g : 2*(b:ℝ) ≤ n := by exact_mod_cast hb
  have t : (m:ℝ)/n*n = m := div_mul_cancel₀ _ (by positivity)
  have w := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (m:ℝ)/n)
  have l : 2*rescale n m b ≤ m := by
    exact_mod_cast (show 2*(rescale n m b:ℝ) ≤ m by linarith)
  rw [hh,hk,shrunk,Nat.cast_sub hb,Nat.cast_sub l,abs_le]
  push_cast
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by omega⟩

theorem shrink_axis (_hn : 0 < n) (hh : 0 < h) (hk : 0 < k)
    (g : (m:ℝ)/n*h ≤ k) (i : ℕ) : (rescale n m i:ℝ)/k ≤ (i:ℝ)/h := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (rescale_fraction n m i).1
    (by positivity : 0 ≤ (h:ℝ)), mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (i:ℝ))]

theorem Band.tracks (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hn : 0 < n) (hk : 0 < k) (g : (m:ℝ)/n*h ≤ k) (hj : j ≤ h)
    (w : Band c s a β n m h k i j u) :
    Track c s a h (i+u) j ∧ Track c s a k (rescale n m i) (rescale n m j) := by
  let x := ((i+u:ℕ):ℝ)/h
  have hh := w.large
  have hx : x ≤ 1 := w.edge.trans (by nlinarith [sq_nonneg c])
  have e := shrink_axis hn hh hk g
  have f : (rescale n m i:ℝ)/k ≤ x :=
    (e i).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right i u))
      (by positivity))
  have left := band_gap hc hs hu (show 0 ≤ x by positivity) w.edge ha w.angle
  have right := band_gap hc hs hu (show 0 ≤ x by positivity) w.edge ha
    ((add_le_add_left (e j) (a*s*c)).trans w.angle)
  have y : (j:ℝ)/h ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj)
  have fit {a b : ℕ} (hb : 0 < b) (l : (a:ℝ)/b ≤ 1) : a ≤ b :=
    Nat.cast_le.mp ((div_le_one (by positivity)).mp l)
  exact ⟨⟨hh,fit hh hx,hj,w.size,fun t ht => (left t ht).1,fun t ht => (left t ht).2⟩,
    ⟨hk,fit hk (f.trans hx),fit hk ((e j).trans y),w.other,
      fun t ht => (right t ⟨ht.1,ht.2.trans f⟩).1,
      fun t ht => (right t ⟨ht.1,ht.2.trans f⟩).2⟩⟩

end SpinLattice
