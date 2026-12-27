import LpiIdeal
import LpiMoveMass

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

omit [DecidableEq D] in
theorem sand_move (L R : Sq D) (A : Sq D) (g : ℕ → Pol) (n : ℕ) :
    Sand L R (SeriesMove (Letter A) g n) =
    SeriesMove (Letter (L * A * R)) (fun i => Sand L R (g i)) n := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul,map_mul,map_pow,sand_letter]

omit [DecidableEq D] in
theorem sand_repeat {U : Sq D} (hu : U*U=U) (g : Pol) :
    Sand U U (Sand U U g) = Sand U U g := by
  classical
  rw [← AlgHom.comp_apply, sand_comp,hu]

omit [DecidableEq D] in
theorem sand_gain (U : Sq D) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (n : ℕ) (p : Pol), p.IsHomogeneous n →
    Mass (Scale 1) (Sand U U p) ≤ b^n * Mass (Scale 1) p := by
  obtain ⟨b,hb,he⟩ := mass_substitution (Sand U U) 1 zero_le_one
  refine ⟨b,hb,fun n p hp => (he p).trans ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => le_of_eq ?_
  have h := hp (mem_support_iff.mp ha)
  have e : a.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact h
  simp only [e,one_pow,mul_one]
  exact mul_comm _ _


end LocalPolynomialInterpolation
