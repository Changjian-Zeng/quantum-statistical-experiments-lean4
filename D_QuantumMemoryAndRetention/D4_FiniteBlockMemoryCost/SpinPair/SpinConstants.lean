import SpinContact
import SpinRadii

noncomputable section
namespace SpinLattice
open QuantumCommon Real
set_option maxHeartbeats 1000000

variable {p q c s u v ℓ a b r : ℝ}

/-- A common choice of the neighborhood and the three positive tolerances
for the two retained families. -/
theorem constants
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2 = 1)
    (h : arcTie p q c s u v ℓ a b r) (hL : 0 < bandLevel p q s a b r ℓ) :
    ∃ (τ R β ε ρ : ℝ), 0 < τ ∧ 0 < R ∧ 0 < β ∧ 0 < ε ∧ 0 < ρ ∧
      ∀ z : ℝ, |z-r| < ρ → 2*R ≤ z ∧ z ≤ 1/2-R ∧
        2*β+spinSlope p*(-((1-2*r)*u^2)+τ+ε) ≤ spinDiv z p ∧
        2*β+spinSlope q*(-((1-2*r)*(s*v-c*u)^2)+τ+ε) ≤ spinDiv z q := by
  obtain ⟨left,right,_⟩ := arc_level hp hp' hq hq' h
  obtain ⟨_,_,_,_,_,_,_,_,hr,hr',_⟩ := h
  have pos := sub_pos.mpr hr'
  have sp := spin_slope_pos hp hp'
  have sq := spin_slope_pos hq hq'
  let L := bandLevel p q s a b r ℓ
  let t := L / (4*(1+spinSlope p+spinSlope q))
  have tpos : 0 < t := div_pos hL (by positivity)
  have eq : t * (4*(1+spinSlope p+spinSlope q)) = L :=
    div_mul_cancel₀ _ (by positivity)
  have l : 2*t+spinSlope p*(t+t) < L := by
    linarith only [eq,tpos,mul_pos tpos sp,mul_pos tpos sq]
  have g : 2*t+spinSlope q*(t+t) < L := by
    linarith only [eq,tpos,mul_pos tpos sp,mul_pos tpos sq]
  let R := c*s * min (r/4) ((1/2-r)/2)
  have rp : 0 < R := mul_pos (mul_pos hc hs) (lt_min (by positivity) (by positivity))
  have bound : R ≤ min (r/4) ((1/2-r)/2) :=
    mul_le_of_le_one_left (le_min (by positivity) (by positivity))
      (by nlinarith only [unit,sq_nonneg (c-s)])
  have rl : 2*R < r := by linarith only [hr,bound.trans (min_le_left _ _)]
  have ru : r < 1/2-R := by linarith only [hr',bound.trans (min_le_right _ _)]
  have ep : L = spinDiv r p + spinSlope p*((1-2*r)*u^2) := by
    unfold L
    rw [← left,arcEnergy]
    ring
  have eq' : L = spinDiv r q + spinSlope q*((1-2*r)*(s*v-c*u)^2) := by
    unfold L
    rw [← right,arcEnergy]
    ring
  obtain ⟨d,hd,f⟩ := Bounds.near_contact hp hp' hr hr' rp rl ru ep l
  obtain ⟨e,he,k⟩ := Bounds.near_contact hq hq' hr hr' rp rl ru eq' g
  refine ⟨t,R,t,t,min d e,tpos,rp,tpos,tpos,lt_min hd he,?_⟩
  intro z hz
  obtain ⟨a₁,a₂,a₃⟩ := f z (lt_min_iff.mp hz).1
  exact ⟨a₁,a₂,a₃,(k z (lt_min_iff.mp hz).2).2.2⟩

end SpinLattice

#print axioms SpinLattice.constants
