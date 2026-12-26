import ScalarCone

noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 1800000

variable {R : Type u} [CommRing R] [Algebra ℝ R] {q : Set R}

theorem radius_lower (h : UnitCone q) {z : R} (hz : ∀ {x}, x ∈ q → z*x ∈ q)
    {r : ℝ} {p : R} (hp : p ∈ q) (ep : r • p - z*p - 1 ∈ q) :
    r • p - 1 ∈ q := by
  have eq : r • p - 1 = (r • p - z*p - 1) + z*p := by abel
  rw [eq]
  exact h.add ep (hz hp)

theorem positive_radius (h : UnitCone q) {z : R} (hz : ∀ {x}, x ∈ q → z*x ∈ q)
    {r : ℝ} (hr : r ∈ LimitSet q z) : 0 < r := by
  obtain ⟨p,hp,ep⟩ := hr
  by_contra! hn
  apply h.proper
  have a := h.add (radius_lower h hz hp ep) (h.scale (neg_nonneg.mpr hn) hp)
  rwa [neg_smul,show r • p - 1 + -(r • p) = -(1:R) by abel] at a

theorem positive_limit (h : UnitCone q) {z : R} (hz : ∀ {x}, x ∈ q → z*x ∈ q)
    {r : ℝ} (hr : r ∈ LimitSet q z) {v : R} (hv : r • v - z*v - 1 ∈ q) :
    v ∈ q := by
  have rpos := positive_radius h hz hr
  obtain ⟨p,hp,ep⟩ := hr
  obtain ⟨c,hc,ec⟩ := h.bound p
  let B : Set ℝ := {b | v + b • p ∈ q}
  have ne : B.Nonempty := by
    obtain ⟨d,hd,ed⟩ := h.bound (-v)
    refine ⟨d*r,?_⟩
    have a := h.add ed (h.scale hd.le (radius_lower h hz hp ep))
    change v + (d*r) • p ∈ q
    rw [show v + (d*r) • p = d • (1:R) - (-v) + d • (r • p - 1) by module]
    exact a
  by_contra hn
  have lower : ∀ b ∈ B, 0 ≤ b := by
    intro b hb
    by_contra! neg
    apply hn
    have a := h.add hb (h.scale (neg_nonneg.mpr neg.le) hp)
    rwa [neg_smul,add_neg_cancel_right] at a
  have bd : BddBelow B := ⟨0,fun _ hb => lower _ hb⟩
  obtain ⟨b,hb,small⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf B) (mul_pos (inv_pos.mpr rpos) (inv_pos.mpr hc)))
  have step : r • (v + b • p) - 1 ∈ q := by
    have a := h.add (h.add hv (h.scale (lower b hb) (h.add ep h.one))) (hz hb)
    rw [show r • (v + b • p) - 1 = (r • v - z*v - 1) +
        b • (r • p - z*p - 1 + 1) + z * (v + b • p) by
          rw [mul_add,mul_smul_comm]
          module]
    exact a
  have drop : b - r⁻¹*c⁻¹ ∈ B := by
    have a := h.scale (inv_pos.mpr hc).le ec
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at a
    have u := h.scale (inv_pos.mpr rpos).le (h.add step a)
    rw [show r • (v + b • p) - 1 + (1 - c⁻¹ • p) =
        r • (v + b • p) - c⁻¹ • p by abel,smul_sub,smul_smul,inv_mul_cancel₀ rpos.ne',
        one_smul,smul_smul] at u
    change v + (b - r⁻¹*c⁻¹) • p ∈ q
    rwa [sub_smul,← add_sub_assoc]
  exact (not_lt_of_ge (csInf_le bd drop)) (sub_lt_iff_lt_add.mpr small)

end JointGrid
#print axioms JointGrid.radius_lower
#print axioms JointGrid.positive_radius
#print axioms JointGrid.positive_limit