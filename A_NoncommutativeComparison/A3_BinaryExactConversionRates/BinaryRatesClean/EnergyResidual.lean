import ReadMatrix
import EnergyTangent

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {L : Type}

def twin (W : Packet L) : Packet L := conjInput (invInput W)

theorem twin_val (W : Packet L) (l : L) :
    (show Sq W.D from (twin W).val l) = ((W.val l)⁻¹)ᵀ := by
  change (((W.val l)⁻¹)ᴴ)ᵀ = _
  rw [(W.hp l).inv.1.eq]

theorem twin_form (W : Packet L) (l : L) (x : W.D → ℂ) :
    inverseForm ((twin W).val l) x = (star (star x) ⬝ᵥ W.val l *ᵥ star x).re := by
  refine (congrArg (fun A : Sq W.D => inverseForm A x) (twin_val W l)).trans ?_
  rw [inverseForm, ← transpose_nonsing_inv,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (W.hp l).isUnit),
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm, star_star]

theorem residual_eq {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (a : A.PosDef) (x y : D → ℂ) :
    inverseForm A x + (star y ⬝ᵥ A *ᵥ y).re - 2 * (star y ⬝ᵥ x).re =
      (star (A⁻¹ *ᵥ x - y) ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ x - y)).re := by
  have e : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp a.isUnit), one_mulVec]
  have q : (star (A⁻¹ *ᵥ x) ⬝ᵥ A *ᵥ y).re = (star y ⬝ᵥ x).re := by
    rw [star_dotProduct (A⁻¹ *ᵥ x) (A *ᵥ y), star_mulVec, a.1.eq, ← dotProduct_mulVec,
      e, Complex.star_def, Complex.conj_re]
  rw [mulVec_sub, e, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, q, inverse_eval a]
  ring

theorem uniform_quad [Fintype L] (W : Packet L) [Nonempty W.D] [Nonempty L] :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ i (x : W.D → ℂ),
      d * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ W.val i *ᵥ x).re ∧
      (star x ⬝ᵥ W.val i *ᵥ x).re ≤ C * (star x ⬝ᵥ x).re := by
  obtain ⟨d, K, p, q, h⟩ := direction_interval W.hp
  refine ⟨d, K*d, p, mul_pos q p, fun i x => ?_⟩
  have a := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp (h i).1).dotProduct_mulVec_nonneg x)).1
  have b := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp (h i).2).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec, dotProduct_smul,
    ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at a b
  exact ⟨sub_nonneg.mp a, sub_nonneg.mp b⟩

end CircleRead

#print axioms CircleRead.twin
#print axioms CircleRead.twin_val
#print axioms CircleRead.twin_form
#print axioms CircleRead.residual_eq
#print axioms CircleRead.uniform_quad
