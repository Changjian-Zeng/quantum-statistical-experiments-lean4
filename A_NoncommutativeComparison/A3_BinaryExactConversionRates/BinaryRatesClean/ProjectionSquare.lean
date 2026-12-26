import TiltGram

noncomputable section
namespace SphereMoments
open Matrix QCert CircleLimits RegularBridge
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D] {G A B : Sq D}

theorem projection_square (h : G.PosDef) (a : A.IsHermitian) (B : Sq D) (v w : D → ℂ) :
    quad G w - 2 * (star w ⬝ᵥ (A *ᵥ v)).re + quad B v =
      quad G (w - G⁻¹ *ᵥ (A *ᵥ v)) + quad (B - A * G⁻¹ * A) v := by
  let y := G⁻¹ *ᵥ (A *ᵥ v)
  have eq : G *ᵥ y = A *ᵥ v := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp h.isUnit),
      one_mulVec]
  have cross : (star y ⬝ᵥ (G *ᵥ w)).re = (star w ⬝ᵥ (A *ᵥ v)).re := by
    rw [dotProduct_mulVec, ← h.1.eq, ← star_mulVec, eq, star_dotProduct (A *ᵥ v) w,
      Complex.star_def, Complex.conj_re]
  have diag : star y ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((A * G⁻¹ * A) *ᵥ v) := by
    unfold y
    rw [star_mulVec, h.inv.1.eq, ← dotProduct_mulVec, star_mulVec, a.eq,
      ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  change _ = quad G (w - y) + _
  simp only [quad, sub_mulVec, mulVec_sub, star_sub, eq, sub_dotProduct, dotProduct_sub,
    Complex.sub_re, cross, diag]
  ring

theorem projection_iff (h : G.PosDef) (a : A.IsHermitian) (b : B.IsHermitian) :
    B ≤ A * G⁻¹ * A ↔ ∀ v : D → ℂ, ∃ w : D → ℂ,
      quad G w - 2 * (star w ⬝ᵥ (A *ᵥ v)).re + quad B v ≤ 0 := by
  constructor
  · intro l v
    refine ⟨G⁻¹ *ᵥ (A *ᵥ v), ?_⟩
    have pos := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp l).dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at pos
    rw [projection_square h a, sub_self]
    simp only [quad, mulVec_zero, dotProduct_zero, Complex.zero_re, zero_add, sub_mulVec,
      dotProduct_sub, Complex.sub_re]
    exact sub_nonpos.mpr (sub_nonneg.mp pos)
  · intro l
    have ha : (A * G⁻¹ * A).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, a.eq, h.inv.1.eq,
        Matrix.mul_assoc]
    apply read_le b ha
    intro v
    obtain ⟨w, hw⟩ := l v
    have pos : 0 ≤ quad G (w - G⁻¹ *ᵥ (A *ᵥ v)) :=
      (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg _)).1
    rw [projection_square h a] at hw
    have r := (le_add_of_nonneg_left pos).trans hw
    rw [quad, sub_mulVec, dotProduct_sub, Complex.sub_re] at r
    exact sub_nonpos.mp r

end SphereMoments

#print axioms SphereMoments.projection_square
#print axioms SphereMoments.projection_iff
