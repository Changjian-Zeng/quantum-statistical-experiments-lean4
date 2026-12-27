import LpiGrid

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
omit [DecidableEq D] in
theorem project_move {H P U : Sq D} (hh : H*H=H) (hu : U*U=U)
    (a : Below H P) (b : Below P U) {g : ℕ → Pol}
    (hg : ∀ j, Sand (P-H) (P-H) (g j) = g j) (n : ℕ) :
    Sand (U-H) (U-H) (SeriesMove (Letter (P-U)) g n) = SeriesMove (Letter (P-U)) g n := by
  have ht : (U-H)*(P-U)*(U-H) = P-U := by
    have hx := a.trans b
    rw [Matrix.mul_sub (U-H) P U,Matrix.sub_mul U H P,Matrix.sub_mul U H U,b.1,a.2,hx.2,hu]
    rw [show P-H-(U-H) = P-U by abel,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      b.2,hu,a.1,hx.1,sub_self,sub_zero]
  have hc := below_diff a b hh
  have hf : (fun i => Sand (U-H) (U-H) (g i)) = g := by
    classical
    funext i
    conv_lhs => arg 2; rw [← hg i]
    rw [← AlgHom.comp_apply,sand_comp,hc.1,hc.2,hg]
  rw [sand_move,ht,hf]

theorem project_node {H P U : Sq D} (hh : H*H=H) (hu : U*U=U) (hp : P*P=P)
    (a : Below H P) (b : Below P U) {g : ℕ → Pol}
    (hg : ∀ j, Sand (P-H) (P-H) (g j) = g j) {q : Pol} {l n : ℕ}
    (hq : q - SeriesMove (Letter (P-U)) g n ∈ (DefectIdeal P)^l) :
    Sand (U-H) (U-H) q - SeriesMove (Letter (P-U)) g n ∈ (DefectIdeal P)^l := by
  have h := compatible_map a b hp (U-H) hq
  rwa [map_sub,project_move hh hu a b hg] at h


end LocalPolynomialInterpolation
