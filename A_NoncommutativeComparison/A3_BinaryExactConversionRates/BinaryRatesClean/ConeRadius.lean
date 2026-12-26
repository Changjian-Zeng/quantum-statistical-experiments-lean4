import PositiveLimit
import MaximalCone
import ScalarState
noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 2500000
variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R}

theorem nearby (h : UnitCone q) {z v : R} {r : ℝ}
    (a : r • v - z*v - 1 ∈ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t-r| < ε →
      t • ((2:ℝ) • v) - z*((2:ℝ) • v) - 1 ∈ q := by
  obtain ⟨c,hc,hv⟩ := h.bound v
  obtain ⟨b,hb,hw⟩ := h.bound (-v)
  let k := max c b
  have kp : 0 < k := hc.trans_le (le_max_left c b)
  have br : ∀ u : ℝ, |u| < (2*k)⁻¹ →
      ((1:ℝ)/2) • (1:R) + u • v ∈ q := by
    intro u hu
    have l : |u| * k < 1/2 := by
      rw [← one_div,lt_div_iff₀ (by positivity)] at hu
      nlinarith
    rcases le_total 0 u with p|p
    · rw [abs_of_nonneg p] at l
      have m := h.scale (show 0 ≤ 1/2-u*b by nlinarith [show b ≤ k from le_max_right c b]) h.one
      have t := h.add m (h.scale p hw)
      rw [smul_sub,smul_neg,sub_neg_eq_add,smul_smul,← add_assoc,← add_smul,
        sub_add_cancel] at t
      exact t
    · rw [abs_of_nonpos p] at l
      have m := h.scale (show 0 ≤ 1/2-(-u)*c by nlinarith [show c ≤ k from le_max_left c b]) h.one
      have t := h.add m (h.scale (neg_nonneg.mpr p) hv)
      rw [smul_sub,smul_smul,neg_smul,sub_neg_eq_add,← add_assoc,← add_smul,
        sub_add_cancel] at t
      exact t
  refine ⟨(2*k)⁻¹,by positivity,fun t ht => ?_⟩
  have e := h.scale (show (0:ℝ) ≤ 2 by norm_num) (h.add a (br (t-r) ht))
  convert e using 1
  rw [mul_smul_comm]
  module

theorem boundary_value (h : UnitCone q) {z : R} (hz : ∀ {x}, x ∈ q → z*x ∈ q) :
    ∃ r : ℝ, ∀ v : R, r • v - z*v - 1 ∉ q := by
  obtain ⟨c,hc,cz⟩ := h.bound z
  have ne : (LimitSet q z).Nonempty := by
    refine ⟨c+1,1,h.one,?_⟩
    rw [add_smul,one_smul,mul_one,add_sub_right_comm,add_sub_cancel_right]
    exact cz
  have low : BddBelow (LimitSet q z) :=
    ⟨0,fun _ a => (positive_radius h hz a).le⟩
  let r := sInf (LimitSet q z)
  refine ⟨r,?_⟩
  intro v hv
  obtain ⟨ε,hε,he⟩ := nearby h hv
  obtain ⟨a,ha,ar⟩ := exists_lt_of_csInf_lt ne (show r < r+ε by linarith)
  have ra : r ≤ a := csInf_le low ha
  have vp := positive_limit h hz ha (he a (abs_lt.mpr ⟨by linarith,by linarith⟩))
  have lt : r - ε/2 ∈ LimitSet q z :=
    ⟨(2:ℝ) • v,vp,he _ (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩
  have rr : r ≤ r - ε/2 := csInf_le low lt
  linarith

theorem cone_state (h : UnitCone q) (ps : Products S) (st : Stable S q) :
    ∃ f : R →ₐ[ℝ] ℝ, ∀ x ∈ q, 0 ≤ f x := by
  obtain ⟨p,sub,hp,sp,ex⟩ := maximal_cone h st
  have eig : ∀ z ∈ S, ∃ r : ℝ, ∀ x : R, Line p (r • x - z*x) := by
    intro z hz
    obtain ⟨r,bad⟩ := boundary_value hp (z := z) (fun h => sp hz h)
    exact ⟨r,extreme_line hp sp ex bad⟩
  obtain ⟨f,hf⟩ := scalar_state hp ps sp eig
  exact ⟨f,fun x hx => hf x (sub hx)⟩

end JointGrid
#print axioms JointGrid.nearby
#print axioms JointGrid.boundary_value
#print axioms JointGrid.cone_state
