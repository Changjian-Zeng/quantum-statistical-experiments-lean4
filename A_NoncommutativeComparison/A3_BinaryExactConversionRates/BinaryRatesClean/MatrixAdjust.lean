import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix QCert RegularBridge ExteriorPowers PeakForms JointGrid Real
open scoped MatrixOrder ComplexOrder

theorem reverse_scale_order {D : Type} [Fintype D] [DecidableEq D] {A B : Sq D}
    (ha : A.PosDef) (hb : B.PosDef) {t : ℝ} (ht : 0 ≤ t) (le : A ≤ t • B) :
    B⁻¹ ≤ t • A⁻¹ := by
  apply read_le hb.inv.1
  · rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, ha.inv.1.eq]
  intro x
  rw [smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul,
    mul_comm t]
  have a : 0 ≤ inverseForm A x :=
    (Complex.nonneg_iff.mp (ha.inv.posSemidef.dotProduct_mulVec_nonneg x)).1
  apply (inverse_order hb x (mul_nonneg a ht)).mp
  rw [← smul_smul]
  exact ((inverse_order ha x a).mpr le_rfl).trans (smul_le_smul_of_nonneg_left le a)

variable {L : Type} [Fintype L] {I : Type*} {p : I → L → ℝ} {w : L → ℝ}
    {N : I → ∀ W : Packet L, Sq W.D} {C : ℝ}

theorem adjust_matrix (n : ∀ i, Compatible (N i)) (W : Packet L) (x : W.D → ℂ)
    (u : star x ⬝ᵥ x = 1)
    (f : ∀ i, ∃ j, p j = w ∧ (N j W)⁻¹ ≤ exp (C * dist (p i) w) • (N i W)⁻¹) :
    Adjusts p (sectionValue N W x) w := by
  apply adjusts_of_dist (C := C)
  intro i
  obtain ⟨j, e, le⟩ := f i
  refine ⟨j, e, ?_⟩
  have bound := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp le).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul,
    ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at bound
  have a : inverseForm (N j W) x ≤ exp (C * dist (p i) w) * inverseForm (N i W) x :=
    sub_nonneg.mp bound
  have b := log_le_log (inverse_pos ((n j).pos W) u) a
  rw [log_mul (exp_pos _).ne' (inverse_pos ((n i).pos W) u).ne', log_exp, add_comm] at b
  exact b

theorem adjust_forward (n : ∀ i, Compatible (N i)) (W : Packet L) (x : W.D → ℂ)
    (u : star x ⬝ᵥ x = 1)
    (f : ∀ i, ∃ j, p j = w ∧ N i W ≤ exp (C * dist (p i) w) • N j W) :
    Adjusts p (sectionValue N W x) w := by
  apply adjust_matrix (C := C) n W x u
  intro i
  obtain ⟨j, e, le⟩ := f i
  exact ⟨j, e, reverse_scale_order ((n i).pos W) ((n j).pos W) (exp_pos _).le le⟩

end CircleLimits

#print axioms CircleLimits.reverse_scale_order
#print axioms CircleLimits.adjust_matrix
#print axioms CircleLimits.adjust_forward
