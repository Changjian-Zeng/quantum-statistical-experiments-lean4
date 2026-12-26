import PerturbBase

noncomputable section
namespace NearForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 1000000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]
    {A H : Matrix E D ℂ} {ε : ℝ}

theorem perturb_cross (ha : Aᴴ * A ≤ 1)
    (hh : Hᴴ * H ≤ ε ^ 2 • (1 : Sq D)) (he : 0 ≤ ε) :
    Aᴴ * H + Hᴴ * A ≤ (2 * ε) • (1 : Sq D) := by
  rcases he.eq_or_lt with hz | hp
  · subst ε
    have z : Hᴴ * H ≤ 0 := by simpa using hh
    have eq := Matrix.conjTranspose_mul_self_eq_zero.mp
      (le_antisymm z (Matrix.posSemidef_conjTranspose_mul_self H).nonneg)
    simp [eq]
  have ps := Matrix.posSemidef_conjTranspose_mul_self (ε • A - H)
  have eq : (ε • A - H)ᴴ * (ε • A - H) =
      ε ^ 2 • (Aᴴ * A) + Hᴴ * H - ε • (Aᴴ * H + Hᴴ * A) := by
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [eq, ← Matrix.le_iff] at ps
  have p := ps.trans (add_le_add (smul_le_smul_of_nonneg_left ha (sq_nonneg ε)) hh)
  have q := smul_le_smul_of_nonneg_left p (inv_pos.mpr hp).le
  rw [inv_smul_smul₀ hp.ne', ← add_smul, smul_smul,
    show ε⁻¹ * (ε ^ 2 + ε ^ 2) = 2 * ε by field_simp; ring] at q
  exact q

theorem perturb_difference (ha : Aᴴ * A ≤ 1)
    (hh : Hᴴ * H ≤ ε ^ 2 • (1 : Sq D)) (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    (-(3 * ε)) • (1 : Sq D) ≤ (A + H)ᴴ * (A + H) - Aᴴ * A ∧
    (A + H)ᴴ * (A + H) - Aᴴ * A ≤ (3 * ε) • (1 : Sq D) := by
  have eq : (A + H)ᴴ * (A + H) - Aᴴ * A = (Aᴴ * H + Hᴴ * A) + Hᴴ * H := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [eq]
  have idp : (0 : Sq D) ≤ 1 := zero_le_one
  constructor
  · have neg := perturb_cross (A := -A) (by simpa using ha) hh he
    rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add] at neg
    have a := neg_le_neg neg
    rw [neg_neg, ← neg_smul] at a
    exact (smul_le_smul_of_nonneg_right (by linarith : -(3 * ε) ≤ -(2 * ε)) idp).trans
      (a.trans (le_add_of_nonneg_right (Matrix.posSemidef_conjTranspose_mul_self H).nonneg))
  · refine (add_le_add (perturb_cross ha hh he) hh).trans ?_
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right (by nlinarith : 2 * ε + ε ^ 2 ≤ 3 * ε) idp

end NearForms

#print axioms NearForms.perturb_cross
#print axioms NearForms.perturb_difference
