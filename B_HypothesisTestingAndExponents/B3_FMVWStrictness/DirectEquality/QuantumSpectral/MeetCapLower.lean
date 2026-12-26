import QuantumSpectral.MeetCap
import QuantumSpectral.PeelBest

namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

private theorem add_member {G Y : Space 4} {r : ℝ} (g : G ∈ ({shortP,shortQ} : Set (Space 4)))
    (y : Y ∈ bareRegion (flatStates 4 ∪ {Real.exp r • G})) :
    Y ∈ bareRegion (augmentedTests {shortP,shortQ} r) := by
  apply bare_mono _ y
  rintro Z (hz|rfl)
  · exact Or.inl hz
  · exact Or.inr ⟨G,g,rfl⟩

theorem short_lower_interior (r : ℝ) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    shortCap r h • shortJ ∈ bareRegion (augmentedTests {shortP,shortQ} r) := by
  let a := Real.exp (h*(r-shortR))
  let x := a * shortX h
  let y := a * (1/2)
  have ap : 0 < a := Real.exp_pos _
  have hx : 0 < x := mul_pos ap (by linarith [shortX_gt hh.1 hh.2])
  have hy : 0 < y := mul_pos ap (by norm_num)
  have eq : shortCap r h = Real.sqrt (x*y) := by
    have e : x*y = a^2 * (shortX h * (1/2)) := by unfold x y; ring
    rw [e,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ap.le]
    rfl
  have sat : Real.exp ((1/(1-h)) * -(h*r)) *
      ((x*shortU h)^(1/(1-h):ℝ)+(y*shortV h)^(1/(1-h):ℝ)) = 1 := by
    unfold x y
    rw [mul_assoc a (shortX h),shortX_prod,mul_assoc a (1/2)]
    exact short_cap_eq r hh.1 hh.2
  rw [eq]
  apply shortDiag_mid hx.le hy.le
  · apply add_member (G := shortP) (by simp)
    rw [single_dom_iff (shortP_flat.1.smul (Real.exp_pos r).le) (shortDiag_psd hx.le hy.le)]
    refine Or.inr (Or.inr ⟨h,hh,meet_support_left x y r,?_⟩)
    rw [meet_scaled_left hx hy]
    exact sat.le
  · apply add_member (G := shortQ) (by simp)
    rw [single_dom_iff (shortQ_flat.1.smul (Real.exp_pos r).le) (shortDiag_psd hy.le hx.le)]
    refine Or.inr (Or.inr ⟨h,hh,meet_support_right x y r,?_⟩)
    rw [meet_scaled_right hx hy]
    exact sat.le

theorem short_lower (r : ℝ) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    shortCap r h • shortJ ∈ bareRegion (augmentedTests {shortP,shortQ} r) := by
  rcases hh.1.eq_or_lt with z|hz
  · rw [← z,short_cap_zero]
    apply add_member (G := shortP) (by simp)
    exact single_flat_member (shortP_flat.1.smul (Real.exp_pos r).le) shortRho_flat.1
      (by change shortRho.trace.re ≤ 1; rw [shortRho_flat.2,Complex.one_re])
  rcases hh.2.eq_or_lt with z|ho
  · rw [z,short_cap_one,← smul_smul]
    apply add_member (G := shortP) (by simp)
    change Real.exp r • shortCommon ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortP})
    rw [single_dom_iff (shortP_flat.1.smul (Real.exp_pos r).le)
      (shortCommon_psd.smul (Real.exp_pos r).le)]
    right
    left
    rw [Matrix.le_iff,← smul_sub]
    exact (Matrix.le_iff.mp shortCommon_leP).smul (Real.exp_pos _).le
  exact short_lower_interior r ⟨hz,ho⟩

end QuantumSpectral

#print axioms QuantumSpectral.short_lower_interior
#print axioms QuantumSpectral.short_lower
