import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert JointGrid CongruentForms CircleLimits ExteriorPowers
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

theorem section_normalize {D : Type} [Fintype D] {x : D → ℂ} (ne : x ≠ 0) :
    ∃ (r : ℝ) (u : D → ℂ), 0 < r ∧ star u ⬝ᵥ u = 1 ∧ x = r • u := by
  let c := star x ⬝ᵥ x
  have pos : 0 < c := Matrix.dotProduct_star_self_pos_iff.mpr ne
  obtain ⟨p, real⟩ := Complex.pos_iff.mp pos
  have coe : (c.re : ℂ) = c := Complex.ext rfl real
  let r := Real.sqrt c.re
  have pr : 0 < r := Real.sqrt_pos.mpr p
  refine ⟨r, r⁻¹ • x, pr, ?_, (smul_inv_smul₀ pr.ne' x).symm⟩
  have sq : r⁻¹ * r⁻¹ = c.re⁻¹ := by
    rw [← mul_inv, show r * r = c.re from Real.mul_self_sqrt p.le]
  rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul, sq,
    ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv, coe]
  exact inv_mul_cancel₀ pos.ne'

theorem section_point {L : Type} [Fintype L] {I : Type*} {p : I → L → ℝ}
    {N : I → ∀ W : Packet L, Sq W.D} {w : L → ℝ} (nn : ∀ i, 0 ≤ w i)
    (tot : ∑ i, w i = 1) (s : SectionLaw w p N) (W : Packet L) (x : W.D → ℂ)
    (v : AllDegrees w W.val x 1) : ∃ i, p i = w ∧ inverseForm (N i W) x ≤ 2 := by
  have dw : degreePart w = w := by
    funext i
    rw [degreePart, tot, div_one]
  by_cases ne : x = 0
  · obtain ⟨i, hi⟩ := s.has
    exact ⟨i, hi.trans dw, by simp [ne, inverseForm]⟩
  obtain ⟨r, u, pr, unit, e⟩ := section_normalize ne
  have vv : AllDegrees w W.val u (r ^ 2) := by
    intro m hm j
    have a := v m hm j
    rwa [e, one_pow, one_mul, amplitude_scale] at a
  have hd : 0 < ∑ i, w i := by rw [tot]; exact one_pos
  have pos (i : I) : 0 < inverseForm (N i W) u := inverse_pos ((s.valid i).pos W) unit
  obtain ⟨t, mem, le⟩ := fiber_limit nn hd W.hp (pow_pos pr 2) vv pos s.has
    (s.mix W u unit) (s.adjust W u unit) (s.peak W u unit)
  by_contra! fail
  let C : Set ℝ := {z | 2 ≤ r ^ 2 * z}
  have cl : IsClosed C := isClosed_le continuous_const (continuous_const.mul continuous_id)
  have incl : Set.range (fun i : {i // p i = degreePart w} => inverseForm (N i.val W) u) ⊆ C := by
    rintro _ ⟨i, rfl⟩
    change 2 ≤ r ^ 2 * inverseForm (N i.val W) u
    have k := (fail i.val (i.property.trans dw)).le
    rw [e] at k
    exact k.trans_eq (quad_scale (N i.val W)⁻¹ u r)
  have lower : 2 ≤ r ^ 2 * t := closure_minimal incl cl mem
  linarith

end TargetForms

#print axioms TargetForms.section_normalize
#print axioms TargetForms.section_point
