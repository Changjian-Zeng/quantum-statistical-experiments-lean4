import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid PeakForms ExteriorPowers Real
open scoped ComplexOrder MatrixOrder

variable {L : Type} [Fintype L] {I : Type*}

def Monochrome (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ l, ∃ i, (∀ y, slope (p i) y = y l) ∧ ∀ W, N i W = W.val l

variable {p : I → L → ℝ} {N : I → ∀ W : Packet L, Sq W.D}

theorem envelope_le_term (n : ∀ i, Compatible (N i)) (W : Packet L) (y : L → ℝ)
    (z : W.D → ℂ) (i : I) :
    envelope p N W y z ≤ exp (slope (p i) y) * inverseForm (N i W) z := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self i)
  rintro _ ⟨j, rfl⟩
  exact mul_nonneg (exp_pos _).le
    (Complex.nonneg_iff.mp (((n j).pos W).inv.posSemidef.dotProduct_mulVec_nonneg z)).1

theorem envelope_upper (n : ∀ i, Compatible (N i)) (b : Monochrome p N) (W : Packet L)
    (y : L → ℝ) (z : W.D → ℂ) (l : L) :
    envelope p N W y z ≤ quad (exp (y l) • (W.val l)⁻¹) z := by
  obtain ⟨i, e, a⟩ := b l
  refine (envelope_le_term (p := p) n W y z i).trans_eq ?_
  rw [e y, a W, quad, smul_mulVec, dotProduct_smul, ← Complex.coe_smul,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem envelope_lower (n : ∀ i, Compatible (N i)) (ne : Nonempty I) (W : Packet L)
    (y : L → ℝ) (x : W.D → ℂ) (u : star x ⬝ᵥ x = 1) {k : ℝ}
    (f : ∀ i, k ≤ sectionValue N W x i + slope (p i) y) :
    exp k ≤ envelope p N W y x := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  have e := exp_le_exp.mpr (f i)
  rw [sectionValue, exp_add, exp_log (inverse_pos ((n i).pos W) u), mul_comm] at e
  exact e

end CircleLimits

#print axioms CircleLimits.Monochrome
#print axioms CircleLimits.envelope_le_term
#print axioms CircleLimits.envelope_upper
#print axioms CircleLimits.envelope_lower
