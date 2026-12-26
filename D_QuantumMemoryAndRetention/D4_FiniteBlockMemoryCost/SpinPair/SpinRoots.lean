import SpinRootControl
import SpinGrowth
import SpinComparison
import SpinSum

noncomputable section
namespace SpinLattice
open Real Set
set_option maxHeartbeats 1800000
variable {n m h i j k u v : ℕ} {a c s : ℝ}

def margin (c s a : ℝ) := a / waveCeiling c s
def variation (c s a : ℝ) := 2/a*tubeConstant a (waveLip c s a) (margin c s a)
def atStep (c s : ℝ) (h j t : ℕ) := log (stepRatio c s h j t)
def rootAt (c s : ℝ) (h j t : ℕ) := waveRoot c s ((j:ℝ)/h) ((t:ℝ)/h)

structure Track (c s a : ℝ) (h i j : ℕ) : Prop where
  large : 0 < h
  edge : i ≤ h
  side : j ≤ h
  small : (tubeConstant a (waveLip c s a) (margin c s a) + waveLip c s a) * (1/(h:ℝ))
    ≤ margin c s a/2*a
  drift : ∀ t ∈ Icc (0:ℝ) ((i:ℝ)/h), 0 ≤ waveDrift c s t ((j:ℝ)/h)
  disc : ∀ t ∈ Icc (0:ℝ) ((i:ℝ)/h), a^2 ≤ (waveDrift c s t ((j:ℝ)/h))^2 - 4*t*(1-t)

structure Step (c s a : ℝ) (h j t : ℕ) : Prop where
  unit : (t:ℝ)/h ∈ Icc (0:ℝ) 1
  lo : a ≤ rootAt c s h j t
  hi : rootAt c s h j t ≤ waveCeiling c s
  gap : ((t:ℝ)/h)*(1-t/h) ≤ (1-margin c s a)*(rootAt c s h j t)^2
  eq : rootAt c s h j t = waveDrift c s ((t:ℝ)/h) ((j:ℝ)/h) -
    ((t:ℝ)/h)*(1-t/h)/rootAt c s h j t
  pos : 0 < stepRatio c s h j t
  bound : |atStep c s h j t - log (rootAt c s h j t)| ≤ variation c s a/h

variable (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
include hc hs ha
theorem Track.limits (X : Track c s a h i j) :
    0 ≤ waveLip c s a ∧ 0 < margin c s a ∧ margin c s a ≤ 1 ∧ 0 < variation c s a := by
  have z := X.large
  have e : (i:ℝ)/h ∈ Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr X.edge)⟩
  obtain ⟨l,d,g,_⟩ := wave_root_data hc hs ha (by positivity) e X.drift X.disc
  exact ⟨l,d,g,mul_pos (by positivity) (tube_constant_pos ha l d)⟩

include hu
theorem Track.steps (X : Track c s a h i j) (t : ℕ) (ht : t ≤ i) : Step c s a h j t := by
  have z := X.large
  have e : (i:ℝ)/h ∈ Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr X.edge)⟩
  have g : (t:ℝ)/h ∈ Icc (0:ℝ) ((i:ℝ)/h) :=
    ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)⟩
  have o : (t:ℝ)/h ∈ Icc (0:ℝ) 1 := ⟨g.1,g.2.trans e.2⟩
  obtain ⟨l,d,f,w,b,v,r⟩ := wave_root_data hc hs ha (by positivity) e X.drift X.disc
  obtain ⟨p,_,_,u⟩ := wave_tube hc hs hu X.side X.large X.edge ha l d f X.small w b v r t ht
  exact ⟨o,w _ g,((leading_root_data ha o (X.drift _ g) (X.disc _ g)).2.1).trans
    (wave_ceiling hc hs (by positivity) o),v _ g,r _ g,p,u⟩

theorem Track.decay (X : Track c s a h (i+u) j)
    (sz : 1/(h:ℝ) ≤ margin c s a/2*a^2)
    (acc : tubeConstant a (waveLip c s a) (margin c s a)/h ≤ margin c s a/8*a) :
    0 < AngleCircle.entry c s h i j ∧
    log (AngleCircle.entry c s h i j) ≤ -(u:ℝ)*growthRate (margin c s a) := by
  have z := X.large
  have e : ((i+u:ℕ):ℝ)/h ∈ Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr X.edge)⟩
  obtain ⟨l,d,f,w,b,v,r⟩ := wave_root_data hc hs ha (by positivity) e X.drift X.disc
  exact wave_log_decay hc hs hu X.side z X.edge ha l d f X.small w b v r sz acc

end SpinLattice
