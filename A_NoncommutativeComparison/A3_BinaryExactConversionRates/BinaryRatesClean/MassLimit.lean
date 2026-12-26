import FormMass

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [Nonempty D] {B : (D → ℂ) → ℝ}

theorem mass_young (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f g : C(D → ℂ, ℂ)) {δ : ℝ} (hd : 0 ≤ δ) :
    δ * mass B m f ≤ (1 + δ) * mass B m (f - g) + (δ * (1 + δ)) * mass B m g := by
  have i := (mass_int b p m (f - g)).const_mul (1 + δ)
  have j := (mass_int b p m g).const_mul (δ * (1 + δ))
  unfold mass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i j]
  refine integral_mono_ae ((mass_int b p m f).const_mul δ) (i.add j) ?_
  filter_upwards [directions_unit D] with z hz
  change δ * (‖f z‖^2 / B z ^ m) ≤
    (1 + δ) * (‖f z - g z‖^2 / B z ^ m) + (δ * (1 + δ)) * (‖g z‖^2 / B z ^ m)
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (p z hz).le m)
  have h : ‖f z‖ ≤ ‖f z - g z‖ + ‖g z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f z - g z) (g z)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hd).trans ?_
  linarith only [sq_nonneg (‖f z - g z‖ - δ * ‖g z‖)]

variable {m : ℕ} {f : C(D → ℂ, ℂ)} {R : ℝ}

theorem mass_limit_add (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, mass B m (f - g) < ε ∧ mass B m g ≤ R + ε) :
    mass B m f ≤ R := by
  let F := fun δ : ℝ => (1 + δ) * (δ + (R + δ^2))
  have c : Continuous F := by unfold F; fun_prop
  have l : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := c.continuousWithinAt
  rw [show F 0 = R by simp [F]] at l
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  obtain ⟨g, d, e⟩ := h (δ^2) (pow_pos hd 2)
  apply (mul_le_mul_iff_of_pos_left hd).mp
  refine (mass_young b p m f g hd.le).trans ?_
  have a := add_le_add (mul_le_mul_of_nonneg_left d.le (show 0 ≤ 1 + δ by positivity))
    (mul_le_mul_of_nonneg_left e (show 0 ≤ δ * (1 + δ) by positivity))
  exact a.trans_eq (by unfold F; ring)

theorem mass_limit (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, mass B m (f - g) < ε ∧ mass B m g ≤ R) :
    mass B m f ≤ R := by
  apply mass_limit_add b p
  intro ε he
  obtain ⟨g, d, e⟩ := h ε he
  exact ⟨g, d, e.trans (le_add_of_nonneg_right he.le)⟩

end SphereMoments

#print axioms SphereMoments.mass_young
#print axioms SphereMoments.mass_limit_add
#print axioms SphereMoments.mass_limit
