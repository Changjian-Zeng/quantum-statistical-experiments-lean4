import SectionPairIndex

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1450000

variable {D E : Type}

variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Nonempty E]

theorem section_pair_complex (u v : D → ℂ) {A B : Sq D}
    (ha : A.PosDef) (hb : B.PosDef) (C F : Sq E) :
    let z := doubleVector u v E
    star z ⬝ᵥ (((B⁻¹ ⊗ₖ Fᵀ) ⊗ₖ ((A⁻¹)ᵀ ⊗ₖ C)) *ᵥ z) =
      ((inverseForm A u * inverseForm B v : ℝ) : ℂ) * (C*F).trace / (Fintype.card E : ℂ) := by
  have a : star (star u) ⬝ᵥ ((A⁻¹)ᵀ *ᵥ star u) = (inverseForm A u : ℂ) := by
    have e : (A⁻¹).map star = (A⁻¹)ᵀ := by
      change ((A⁻¹)ᴴ)ᵀ = (A⁻¹)ᵀ
      rw [ha.inv.1.eq]
    rw [← e]
    exact source_conj ha u
  have b : star v ⬝ᵥ (B⁻¹ *ᵥ v) = (inverseForm B v : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact hb.inv.1.im_star_dotProduct_mulVec_self v
  dsimp only
  rw [section_swap_form (sectionSwap D E),section_swap_vec,section_swap_mat,
    paired_trace,paired_trace,a,b,section_omega,Complex.ofReal_mul,← mul_div_assoc]

theorem section_pair (u v : D → ℂ) {A B : Sq D} {C F : Sq E}
    (ha : A.PosDef) (hb : B.PosDef) (_hc : C.PosDef) (_hf : F.PosDef) :
    let z := doubleVector u v E
    (star z ⬝ᵥ (((B⁻¹ ⊗ₖ Fᵀ) ⊗ₖ ((A⁻¹)ᵀ ⊗ₖ C)) *ᵥ z)).re =
      inverseForm A u * inverseForm B v * (C*F).trace.re / (Fintype.card E : ℝ) := by
  dsimp only
  rw [section_pair_complex u v ha hb C F,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.re_ofReal_mul]

end TargetForms
#print axioms TargetForms.section_pair_complex
#print axioms TargetForms.section_pair