import ProductEnergy
import EnergyResidual

noncomputable section
namespace CircleRead
open Matrix QCert ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker

variable {D E : Type} [Fintype D] [Fintype E]

theorem pair_quad {A : Sq D} {B : Sq E} (a : A.PosDef) (b : B.PosDef)
    (x : D → ℂ) (y : E → ℂ) :
    (star (pairVec x y) ⬝ᵥ (A ⊗ₖ B) *ᵥ pairVec x y).re =
      (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ B *ᵥ y).re := by
  have p : (star x ⬝ᵥ A *ᵥ x).im = 0 := a.1.im_star_dotProduct_mulVec_self x
  have q : (star y ⬝ᵥ B *ᵥ y).im = 0 := b.1.im_star_dotProduct_mulVec_self y
  rw [pair_mulVec, pair_inner, Complex.mul_re, p, q, zero_mul, sub_zero]

theorem tangent_rigidity {F : Type} [Fintype F] [DecidableEq F] {M C : Sq F}
    (m : M.PosDef) (c : C.PosDef) (z : F → ℂ)
    (h : inverseForm C (M *ᵥ z) ≤ inverseForm M (M *ᵥ z))
    (g : (star z ⬝ᵥ C *ᵥ z).re ≤ (star z ⬝ᵥ M *ᵥ z).re) : C *ᵥ z = M *ᵥ z := by
  have left : M⁻¹ *ᵥ (M *ᵥ z) = z := by
    rw [mulVec_mulVec, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp m.isUnit), one_mulVec]
  have exactM := residual_eq m (M *ᵥ z) z
  rw [left, sub_self, mulVec_zero, dotProduct_zero, Complex.zero_re] at exactM
  have eq : C⁻¹ *ᵥ (M *ᵥ z) = z := by
    by_contra ne
    have p := (Complex.pos_iff.mp (c.dotProduct_mulVec_pos (sub_ne_zero.mpr ne))).1
    have r := residual_eq c (M *ᵥ z) z
    linarith only [exactM, h, g, p, r]
  exact (congrArg (C *ᵥ ·) eq.symm).trans (by
    rw [mulVec_mulVec, mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp c.isUnit), one_mulVec])

theorem pair_unique [DecidableEq D] [DecidableEq E] {A : Sq D} {B : Sq E}
    {C : Sq (D × E)} (a : A.PosDef) (b : B.PosDef) (c : C.PosDef)
    (h : ∀ x y, inverseForm C (pairVec x y) ≤ inverseForm A x * inverseForm B y)
    (g : ∀ x y, (star (pairVec x y) ⬝ᵥ C *ᵥ pairVec x y).re ≤
      (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ B *ᵥ y).re) : C = A ⊗ₖ B := by
  have agree (x : D → ℂ) (y : E → ℂ) :
      C *ᵥ pairVec x y = (A ⊗ₖ B) *ᵥ pairVec x y := by
    apply tangent_rigidity (a.kronecker b) c
    · rw [pair_mulVec, pair_form a b]
      exact h _ _
    · rw [pair_quad a b]
      exact g _ _
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  rw [← pair_basis]
  exact agree _ _

end CircleRead

#print axioms CircleRead.pair_quad
#print axioms CircleRead.tangent_rigidity
#print axioms CircleRead.pair_unique
