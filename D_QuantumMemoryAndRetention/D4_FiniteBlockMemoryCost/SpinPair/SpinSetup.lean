import SpinIntervals
import SpinConstants

noncomputable section
namespace SpinLattice
open Real QuantumCommon SpinGrouped AngleContact Filter
set_option maxHeartbeats 2200000

structure Setup (p q c s u v ℓ a b r : ℝ) where
  τ : ℝ
  R : ℝ
  δ : ℝ
  η : ℝ
  ρ : ℝ
  β₀ : ℝ
  ε : ℝ
  tau : 0 < τ
  radius : 0 < R
  delta : 0 < δ
  eta : 0 < η
  rho : 0 < ρ
  beta : 0 < β₀
  eps : 0 < ε
  narrow : ε ≤ η
  limit : ε ≤ 1
  spread : ε ≤ δ/2
  inner : ρ ≤ δ/4
  tall : ρ ≤ contactFloor a b r
  left : 2*ρ ≤ u^2
  left' : u^2 ≤ 1-2*ρ
  right : 2*ρ ≤ (s*v-c*u)^2
  right' : (s*v-c*u)^2 ≤ 1-2*ρ
  grid : Angles c s (u/v) r τ (min ℓ 1) η δ
  coord : Coordinates c s (u^2) ((s*v-c*u)^2) (u/v) ρ δ η
  energy : ∀ z : ℝ, |z-r| < ρ → 2*R ≤ z ∧ z ≤ 1/2-R ∧
    2*β₀+spinSlope p*(-((1-2*r)*u^2)+τ+ε) ≤ spinDiv z p ∧
    2*β₀+spinSlope q*(-((1-2*r)*(s*v-c*u)^2)+τ+ε) ≤ spinDiv z q

variable {n m : ℕ} {p q c s u v ℓ a b r L β C : ℝ}

theorem setup
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2 = 1)
    (h : arcTie p q c s u v ℓ a b r) (hL : 0 < bandLevel p q s a b r ℓ) :
    Nonempty (Setup p q c s u v ℓ a b r) := by
  obtain ⟨τ,R,γ,E,W,hτ,hR,hγ,hE,hW,w⟩ := constants hp hp' hq hq' hc hs unit h hL
  obtain ⟨e,ex,ey⟩ := tie_radius hc unit h
  obtain ⟨_,_,_,_,_,hl,ha,hb,hr,hr',_⟩ := h
  obtain ⟨δ,η,hd,he,g⟩ := interfaces e hr hr' hτ (lt_min hl one_pos)
  obtain ⟨t,ht,j⟩ := radii e hd he
  have X₀ := X_range e.radius
  have Y₀ := Y_range e
  rw [ex] at X₀
  rw [ey] at Y₀
  let ε := min (min E η) (min 1 (δ/2))
  have x : 0 < ε := by unfold ε; positivity
  have z : ε ≤ E := (min_le_left _ _).trans (min_le_left _ _)
  let F := contactFloor a b r
  have f : 0 < F := contact_floor_pos ha hb hr'
  let B := min (min (δ/4) F) (min W t)
  let A := min (min (u^2/2) ((1-u^2)/2))
    (min ((s*v-c*u)^2/2) ((1-(s*v-c*u)^2)/2))
  have ap : 0 < A := lt_min (lt_min (half_pos X₀.1) (half_pos (sub_pos.mpr X₀.2)))
    (lt_min (half_pos Y₀.1) (half_pos (sub_pos.mpr Y₀.2)))
  let ρ := min A B
  have bp : 0 < ρ := lt_min ap (by unfold B; positivity)
  obtain ⟨x₁,x₂⟩ := (show ρ ≤ u^2/2 ∧ ρ ≤ (1-u^2)/2 from
    le_min_iff.mp ((min_le_left A B).trans (min_le_left _ _)))
  obtain ⟨y₁,y₂⟩ := (show ρ ≤ (s*v-c*u)^2/2 ∧ ρ ≤ (1-(s*v-c*u)^2)/2 from
      le_min_iff.mp ((min_le_left A B).trans (min_le_right _ _)))
  have b₁ := ((min_le_right A B).trans (min_le_left _ _))
  have b₂ := ((min_le_right A B).trans (min_le_right _ _))
  refine ⟨⟨τ,R,δ,η,ρ,γ,ε,hτ,hR,hd,he,bp,hγ,x,(min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    (le_min_iff.mp b₁).1,(le_min_iff.mp b₁).2,by linarith,by linarith,by linarith,
    by linarith,g,?_,?_⟩⟩
  · intro X Y a₁ b₀
    rw [ex,ey] at j
    exact j X Y (a₁.trans_le (le_min_iff.mp b₂).2) (b₀.trans_le (le_min_iff.mp b₂).2)
  · intro X hX
    obtain ⟨l,h,t,y⟩ := w X (hX.trans_le (le_min_iff.mp b₂).1)
    exact ⟨l,h,by linarith only [t,mul_le_mul_of_nonneg_left z (spin_slope_pos hp hp').le],
      by linarith only [y,mul_le_mul_of_nonneg_left z (spin_slope_pos hq hq').le]⟩

end SpinLattice
