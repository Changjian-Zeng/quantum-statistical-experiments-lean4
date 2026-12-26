import SpinInterfaces
import QuantumCommon.ArcTie

noncomputable section
namespace SpinLattice
open Real AngleContact QuantumCommon Topology Filter
set_option maxHeartbeats 1450000

variable {c s r x y δ η u v p q ℓ a b z : ℝ}

theorem normalized_coordinates (hu : 0 < u) (hv : 0 < v) (h : u^2+v^2=1) :
    X (u/v) = u^2 ∧ Y c s (u/v) = (s*v-c*u)^2 := by
  have e : 1+(u/v)^2 = 1/v^2 := by
    field_simp
    linarith only [h]
  rw [X,Y,e]
  constructor <;> field_simp

theorem tie_radius (hc : 0 < c) (unit : c^2+s^2 = 1) (h : arcTie p q c s u v ℓ a b z) :
    Interior c s (u/v) ∧ X (u/v) = u^2 ∧ Y c s (u/v) = (s*v-c*u)^2 := by
  obtain ⟨hu,hs,hv,he,ha,_⟩ := h
  refine ⟨⟨hc,hu.trans hs,unit,div_pos hu hv,?_⟩,normalized_coordinates hu hv he⟩
  rw [← mul_div_assoc,div_lt_iff₀ hv]
  exact sub_pos.mp ha

def inverseRadius (x : ℝ) := √x/√(1-x)

theorem inverse_contact (hr : 0 < r) : inverseRadius (X r) = r := by
  rw [inverseRadius,sqrt_X hr,sqrt_X_compl]
  have d := sqrt_pos.mpr (den_pos r)
  field_simp

theorem radii (e : Interior c s r) (hd : 0 < δ) (hη : 0 < η) :
    ∃ ρ > 0, ∀ x y : ℝ, |x-X r| < ρ → |y-Y c s r| < ρ →
      ∃ R, |R-r| ≤ δ ∧ x = X R ∧ Y c s R = (s*√(1-x)-c*√x)^2 ∧ Y c s R-y < η := by
  obtain ⟨l,t⟩ := X_range e.radius
  have p := sqrt_pos.mpr (sub_pos.mpr t)
  have a : ContinuousAt inverseRadius (X r) := by
    unfold inverseRadius
    fun_prop (disch := exact p.ne')
  have b : ContinuousAt (boundary c s) (X r) := by unfold boundary; fun_prop
  have g := Metric.continuousAt_iff.mp a δ hd
  have k := Metric.continuousAt_iff.mp b (η/2) (half_pos hη)
  obtain ⟨α,hα,f⟩ := g
  obtain ⟨β,hβ,m⟩ := k
  let ρ := min (min α β) (min (min (X r) (1-X r)) (η/2))
  refine ⟨ρ,lt_min (lt_min hα hβ) (lt_min (lt_min l (sub_pos.mpr t)) (half_pos hη)),?_⟩
  intro x y hx hy
  have x₀ := abs_lt.mp (hx.trans_le ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have x₁ := abs_lt.mp (hx.trans_le ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have y₀ := abs_lt.mp (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have h₀ : 0 < x := by linarith only [x₀.1]
  have h₁ : 0 < 1-x := by linarith only [x₁.2]
  have g₀ := f (x := x) (by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have g₁ := m (x := x) (by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq,inverse_contact e.radius] at g₀
  rw [Real.dist_eq,boundary_X e] at g₁
  have q := normalized_coordinates (c := c) (s := s) (sqrt_pos.mpr h₀) (sqrt_pos.mpr h₁)
    (by rw [sq_sqrt h₀.le,sq_sqrt h₁.le]; ring)
  rw [sq_sqrt h₀.le] at q
  refine ⟨inverseRadius x,g₀.le,q.1.symm,q.2,?_⟩
  rw [inverseRadius,q.2]
  change boundary c s x-y < η
  linarith only [(abs_lt.mp g₁).2,y₀.1]

end SpinLattice

