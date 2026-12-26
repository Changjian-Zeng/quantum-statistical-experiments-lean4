import QuantumCommon.BandTip
import QuantumCommon.BandCritical

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

def bandSupport (m : ℕ) (p q x y z g : ℝ) (N : ℕ) : Prop :=
  0 < g ∧ ∀ u ≤ z+N, ∀ v ≤ z+N, bandMargin m p q x y u v g

variable {n m R : ℕ} {p q c s r a b L w P : ℝ}

theorem band_support (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hx : a*spinSlope p=L) (hy : b*spinSlope q=1)
    (hz : (a+b)*spinSlope r=L+1-2*targetRoot s L)
    (hm : 0 < m) (hmn : m ≤ n) (hd : (n:ℝ)-m ≤ w) (hw : 1 ≤ w)
    (hP : 16384 ≤ P) (hT : 8*bandLevel p q s a b r L ≤ P) (hn : P*w^3 ≤ n)
    : bandSupport m p q c s (n*bandLevel p q s a b r L-(n:ℝ)/w^2)
      (bandWidth a b L w) ⌊(n:ℝ)/w^2/2⌋₊ := by
  refine ⟨(band_width ha hb hL hw).1,?_⟩
  intro u hu' v hv
  have hlo := Nat.floor_le (show 0 ≤ (n:ℝ)/w^2/2 by positivity)
  exact band_margins hp hp' hq hq' hc hs hu hr hr' ha hb hL hx hy hz hm hmn hd hw
    hP hT hn (by linarith only [hu',hlo]) (by linarith only [hv,hlo])

theorem band_support_exists (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hL : 0 < L) :
    ∃ T g P : ℝ, 0 < g ∧ 16384 ≤ P ∧
      ∀ {n m : ℕ} {w : ℝ}, 0 < m → m ≤ n → (n:ℝ)-m ≤ w → 1 ≤ w → P*w^3 ≤ n →
      bandSupport m p q c s (n*T-(n:ℝ)/w^2) (g/w) ⌊(n:ℝ)/w^2/2⌋₊ := by
  obtain ⟨a,b,r,ha,hb,hr,hr',hx,hy,hz⟩ := band_levels hp hp' hq hq' hc hs hu hL
  let T := bandLevel p q s a b r L
  refine ⟨T,√((a+b)/(4*max L 1)),max 16384 (8*T),by positivity,le_max_left _ _,?_⟩
  intro n m w hm hmn hd hw hn
  exact band_support hp hp' hq hq' hc hs hu hr hr' ha hb hL hx hy hz hm hmn hd hw
    (le_max_left _ _) (le_max_right _ _) hn

end QuantumCommon
