import LpiAct

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

scoped notation "DefectForm" => (fun {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Sq ι) (i : ι × ι) => Letter ((Matrix.single (Prod.fst i) (Prod.snd i) (1:ℂ) * (1-P)) : Sq ι))
scoped notation "DefectIdeal" => (fun {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Sq ι) => (Ideal.span (Set.range (DefectForm P)) : Ideal (MvPolynomial (ι × ι) ℂ)))

omit [DecidableEq D] in
theorem letter_sum {T : Type} (s : Finset T) (f : T → Sq D) :
    Letter (∑ i ∈ s, f i) = ∑ i ∈ s, Letter (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,letter_add,ih]

omit [DecidableEq D] in
theorem letter_smul (z : ℂ) (A : Sq D) : Letter (z • A) = C z * Letter A := by
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

theorem letter_mem (P A : Sq D) (h : A * P = 0) : Letter A ∈ DefectIdeal P := by
  have he : A * (1-P) = A := by rw [Matrix.mul_sub,Matrix.mul_one,h,sub_zero]
  rw [← he]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.sum_mul,letter_sum]
  refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
  have h1 : Matrix.single i j (A i j) = A i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  change Letter (Matrix.single i j (A i j) * (1-P)) ∈ DefectIdeal P
  rw [h1,Matrix.smul_mul,letter_smul]
  apply Ideal.mul_mem_left
  apply Ideal.subset_span
  exact ⟨(i,j),rfl⟩

theorem defect_map (P L R : Sq D) (h : (1-P) * R * P = 0) :
    Ideal.map (Sand L R) (DefectIdeal P) ≤ DefectIdeal P := by
  apply Ideal.map_le_iff_le_comap.mpr
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,sand_letter]
  apply letter_mem
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h,Matrix.mul_zero,Matrix.mul_zero]


end LocalPolynomialInterpolation
