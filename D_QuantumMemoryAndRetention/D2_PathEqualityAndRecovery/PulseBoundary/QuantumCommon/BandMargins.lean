import QuantumCommon.BandLine
import QuantumCommon.BandSlack

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {p q c s L a b r w t v P : ℝ} {n m : ℕ}

def bandLevel (p q s a b r L : ℝ) :=
  sourceLine p q r a b (targetRoot s L) / (a+b)

theorem band_margins (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hx : a*spinSlope p=L) (hy : b*spinSlope q=1)
    (hz : (a+b)*spinSlope r=L+1-2*targetRoot s L)
    (hm : 0 < m) (hmn : m ≤ n) (hd : (n:ℝ)-m ≤ w) (hw : 1 ≤ w)
    (hP : 16384 ≤ P) (hT : 8*bandLevel p q s a b r L ≤ P) (hn : P*w^3 ≤ n)
    (ht : t ≤ n*bandLevel p q s a b r L-(n:ℝ)/w^2/2)
    (hv : v ≤ n*bandLevel p q s a b r L-(n:ℝ)/w^2/2) :
    bandMargin m p q c s t v (bandWidth a b L w) := by
  have h := band_slack ha hb hL hm hmn hd hw hP hT hn ht hv
  unfold bandLevel at h
  rw [mul_div_cancel₀ _ (add_pos ha hb).ne'] at h
  exact band_line hp hp' hq hq' hc hs hu hr hr' ha hb hL hx hy rfl hz hm
    (band_width ha hb hL hw).1 h

theorem band_levels (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hL : 0 < L) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧ r < 1/2 ∧
      a*spinSlope p=L ∧ b*spinSlope q=1 ∧ (a+b)*spinSlope r=L+1-2*targetRoot s L := by
  have hsp := spin_slope_pos hp hp'
  have hsq := spin_slope_pos hq hq'
  obtain ⟨_,h₁,h₂,_⟩ := target_root hc hs hu hL
  have hz : 0 < L+1-2*targetRoot s L := by
    have hh : s^2 < 1 := by nlinarith
    linarith only [h₁,h₂,hh,mul_lt_mul_of_pos_left hh hL]
  have ha := div_pos hL hsp
  have hb := div_pos one_pos hsq
  obtain ⟨r,hr,hr',hz'⟩ := source_tilt_exists ha hb hz
  exact ⟨_,_,r,ha,hb,hr,hr',div_mul_cancel₀ _ hsp.ne',div_mul_cancel₀ _ hsq.ne',hz'⟩

end QuantumCommon
