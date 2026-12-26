import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon
open scoped MatrixOrder ComplexOrder

theorem contact_error {D : Type} [Fintype D] [DecidableEq D] {A : Sq D} {K : ℝ}
    (h : A.IsHermitian) (le : A ≤ K • (1 : Sq D)) {x y : D → ℂ}
    (u : star x ⬝ᵥ x = 1) (v : star y ⬝ᵥ y = 1) (e : A *ᵥ y = y) :
    (star x ⬝ᵥ (A *ᵥ x)).re ≤ 1 + K * (star (x-y) ⬝ᵥ (x-y)).re := by
  have cross : star y ⬝ᵥ (A *ᵥ x) = star y ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← h.eq, ← star_mulVec, e]
  have eq : (star (x-y) ⬝ᵥ (A *ᵥ (x-y))).re =
      (star x ⬝ᵥ (A *ᵥ x)).re - 1 + (star (x-y) ⬝ᵥ (x-y)).re := by
    simp only [mulVec_sub, e, star_sub, sub_dotProduct, dotProduct_sub,
      cross, u, v, Complex.sub_re, Complex.one_re]
    ring
  have b := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp le).dotProduct_mulVec_nonneg (x-y))).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec,
    dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, eq] at b
  have d : 0 ≤ (star (x-y) ⬝ᵥ (x-y)).re := by rw [jdGram_size_sq]; exact sq_nonneg _
  linarith only [b, d]

end CircleLimits

#print axioms CircleLimits.contact_error
