import QuantumCommon.ArcUpper
import QuantumCommon.ArcInterior

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


def arcRange (p q c s u v r : ℝ) : ℝ :=
  min 1 (min (r/2) (min ((1/2-r)/2)
    (min (arcRegion p r u s) (arcRegion q r (s*v-c*u) s))))

def arcDeficit (p q c s z t f : ℝ) :=
  arcGap c s √(arcCut p z t) √(1-arcCut p z t) (arcCut q z f)

def arcWindow (p q c s r L ε A B : ℝ) : Prop :=
  0 < ε ∧ 0 < A ∧ 0 < B ∧ ∀ d z t f : ℝ, 0 ≤ d → d + |z-r| < ε →
    d/4 ≤ L-t → L-t ≤ 4*d → d/4 ≤ L-f → L-f ≤ 4*d →
    0 < z ∧ z < 1/2 ∧
    0 < arcCut p z t ∧ arcCut p z t < s^2 ∧
    0 < arcCut q z f ∧ arcCut q z f < s^2 ∧
    A*(d+(z-r)^2) ≤ arcDeficit p q c s z t f ∧
    arcDeficit p q c s z t f ≤ B*(d+(z-r)^2)

set_option maxHeartbeats 1200000 in
theorem arc_quadratic (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    arcWindow p q c s r (bandLevel p q s a b r ℓ)
      (arcRange p q c s u v r) ((a+b)/4) (arcUpper p r u v a b) := by
  have hh := h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := hh
  have he := arc_region_pair hp hp' hq hq' hc hs h
  refine ⟨lt_min zero_lt_one (lt_min (by positivity) (lt_min (by linarith) he)),
    by positivity,arc_upper_pos hr hr' ha hb _ _ _,?_⟩
  intro d z t f hd hw ht ht' hf hf'
  unfold arcRange at hw
  simp only [lt_min_iff] at hw
  obtain ⟨hd',hz₁,hz₂,hw₁,hw₂⟩ := hw
  have hz : 0 < z := by linarith [(le_abs_self (z-r)),neg_le_abs (z-r)]
  have hhalf : 1/2-r ≤ 1-2*z := by linarith [le_abs_self (z-r)]
  have hz' : z < 1/2 := by linarith
  obtain ⟨hu₁,hu₂,_⟩ := arc_level hp hp' hq hq' h
  have ht₀ : |t-arcEnergy p r u| ≤ 4*d := by rw [hu₁]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hf₀ : |f-arcEnergy q r (s*v-c*u)| ≤ 4*d := by rw [hu₂]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hi,hi'⟩ := arc_cut_inside hp hp' hr hr' hz hhalf hd ht₀ hw₁
  obtain ⟨hj,hj'⟩ := arc_cut_inside hq hq' hr hr' hz hhalf hd hf₀ hw₂
  have hx := sq_sqrt hi.le
  have hy : 0 ≤ 1-arcCut p z t := by nlinarith
  have hxy : √(arcCut p z t)^2+√(1-arcCut p z t)^2=1 := by rw [hx,sq_sqrt hy];ring
  have h₁ : arcEnergy p z √(arcCut p z t) = t := by
    rw [arcEnergy,hx,arc_cut_eq hp hp' hz']
  have hl := arc_gap_lower hp hp' hq hq' h hz hz' hxy h₁ hd ht hf
  refine ⟨hz,hz',hi,hi',hj,hj',hl,?_⟩
  apply arc_gap_upper hp hp' hq hq' h hz hhalf (sqrt_nonneg _) (sqrt_nonneg _)
    hxy h₁ hd (by linarith [abs_nonneg (z-r)]) ht' hf' (le_trans (by positivity) hl)
  rw [hx]
  exact arc_cut_bound hp hp' hr hr' hz hhalf hd ht₀

end QuantumCommon
