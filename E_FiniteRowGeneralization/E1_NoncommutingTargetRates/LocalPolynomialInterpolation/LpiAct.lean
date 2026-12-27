import LpiEncode

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

scoped notation "Sand" => (fun {ι : Type} [Fintype ι] (L R : Sq ι) =>
  aeval (R := ℂ) (fun i : ι × ι => ∑ a, ∑ b,
    C (σ := ι × ι) (L a (Prod.fst i) * R (Prod.snd i) b) * X (R := ℂ) (a,b)))

theorem swap_pairs {I : Type} [Fintype I] {M : Type} [AddCommMonoid M]
    (f : I → I → I → I → M) :
    ∑ i, ∑ j, ∑ x, ∑ y, f i j x y = ∑ x, ∑ y, ∑ j, ∑ i, f i j x y := by
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [DecidableEq D] in
theorem sand_letter (L R A : Sq D) : Sand L R (Letter A) = Letter (L * A * R) := by
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem letter_single (i j : D) : Letter (Matrix.single i j 1) = (X (i,j) : Pol) := by
  simp [Matrix.single_apply,ite_and,apply_ite,ite_mul,Finset.sum_ite_irrel]

theorem sand_basis (L R : Sq D) (i j : D) :
    Sand L R (X (i,j)) = Letter (L * Matrix.single i j 1 * R) := by
  rw [← sand_letter,letter_single]

theorem sand_comp (L R M N : Sq D) :
    (Sand L R).comp (Sand M N) = Sand (L*M) (N*R) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  simp only [AlgHom.comp_apply,sand_basis,sand_letter,Matrix.mul_assoc]

omit [DecidableEq D] in
theorem sand_hom (L R : Sq D) {f : Pol} (h : f.IsHomogeneous n) :
    (Sand L R f).IsHomogeneous n := by
  let g := fun i : D × D => ∑ a, ∑ b,
    C (σ := D × D) (L a i.1 * R i.2 b) * X (R := ℂ) (a,b)
  have hs (a : D × D) : (g a).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    simpa using (isHomogeneous_C (D × D) (L i a.1 * R a.2 j)).mul (isHomogeneous_X ℂ (i,j))
  simpa only [one_mul] using h.aeval g hs

end LocalPolynomialInterpolation
