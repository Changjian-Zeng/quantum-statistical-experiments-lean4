import QuantumSpectral.MeetShortRank
import QuantumSpectral.MeetPairData
import QuantumSpectral.SingleDom
import QuantumSpectral.GroupsScale

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


theorem shortRho_scale (a : ℝ) :
    Real.exp a • shortRho = shortDiag (Real.exp a / 2) (Real.exp a / 2) := by
  rw [shortRho,shortJ_diag,shortDiag_smul,shortDiag_smul,mul_one,← mul_div_assoc,mul_one]

theorem short_interior_iff {P : Space 4} (p : P.PosSemidef) (k : shortA*P=shortCommon)
    (a : ℝ) :
    Real.exp a • shortRho ∈ bareRegion (augmentedTests {P} (Real.log (33/16))) ↔
    a ≤ 0 ∨ ∃ h : ℝ, 0<h ∧ h<1 ∧
      (matPosRpow (tilt (Real.exp (Real.log (33/16)) • P) (Real.exp a • shortRho) h)
        (1/(1-h))).trace.re ≤ 1 := by
  rw [augmentedTests,image_singleton,single_dom_iff (p.smul (Real.exp_pos _).le)
    (shortRho_flat.1.smul (Real.exp_pos a).le),trace_smul,shortRho_flat.2,Complex.smul_re,
    smul_eq_mul,Complex.one_re,mul_one,Real.exp_le_one_iff]
  constructor
  · rintro (l|e|⟨h,hi,_,t⟩)
    · exact Or.inl l
    · exact Or.inl (short_endpoint p k e)
    · exact Or.inr ⟨h,hi.1,hi.2,t⟩
  · rintro (l|⟨h,h₀,h₁,t⟩)
    · exact Or.inl l
    refine Or.inr (Or.inr ⟨h,⟨h₀,h₁⟩,?_,t⟩)
    apply (moment_support_scale p _ _ _).mp
    change supportProj P * shortRho = shortRho
    rw [shortRho,Matrix.mul_smul,(shortA_compress p k).2]

theorem short_bound_left {a : ℝ}
    (H : Real.exp a • shortRho ∈ bareRegion (augmentedTests {shortP} (Real.log (33/16)))) :
    a ≤ 0 ∨ ∃ h : ℝ, 0<h ∧ h<1 ∧
      (matPosRpow (tilt (Real.exp (Real.log (33/16)) • shortP) (Real.exp a • shortRho) h)
        (1/(1-h))).trace.re ≤ 1 :=
  (short_interior_iff shortP_flat.1 shortA_P a).mp H

theorem short_bound_right {a : ℝ}
    (H : Real.exp a • shortRho ∈ bareRegion (augmentedTests {shortQ} (Real.log (33/16)))) :
    a ≤ 0 ∨ ∃ h : ℝ, 0<h ∧ h<1 ∧
      (matPosRpow (tilt (Real.exp (Real.log (33/16)) • shortQ) (Real.exp a • shortRho) h)
        (1/(1-h))).trace.re ≤ 1 :=
  (short_interior_iff shortQ_flat.1 shortA_Q a).mp H

end QuantumSpectral

#print axioms QuantumSpectral.shortRho_scale
#print axioms QuantumSpectral.short_interior_iff
#print axioms QuantumSpectral.short_bound_left
#print axioms QuantumSpectral.short_bound_right
