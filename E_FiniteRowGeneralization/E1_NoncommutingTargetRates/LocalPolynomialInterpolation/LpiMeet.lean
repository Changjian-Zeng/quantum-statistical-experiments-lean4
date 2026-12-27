import LpiPlane

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

theorem defect_meet (P R U : Sq D) (hp : P*P=P) (hr : R*R=R) (hu : U*U=U)
    (he : LinearMap.range P.mulVecLin ⊓ LinearMap.range R.mulVecLin ≤
      LinearMap.range U.mulVecLin) :
    DefectIdeal U ≤ DefectIdeal P ⊔ DefectIdeal R := by
  let f : Bool → Sq D := fun i => if i then P else R
  obtain ⟨A,ha,hf,hg,_⟩ := slot_split f (fun i => by cases i <;> simp [f,hp,hr]) univ
  let L := A (.inl ())
  have pl : P * L = L := hf true (mem_univ _)
  have rl : R * L = L := hf false (mem_univ _)
  have hl : U * L = L := by
    refine projection_mul_of_le hu (le_trans ?_ he)
    exact le_inf (by rw [← pl,Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _)
      (by rw [← rl,Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _)
  have ht : A (.inr true)*P = 0 := hg true
  have hs : A (.inr false)*R = 0 := hg false
  have hm : L + (A (.inr false) + A (.inr true)) = 1 := by
    simpa [Fintype.sum_sum_type,L,add_comm] using ha
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  let M := Matrix.single a.1 a.2 (1:ℂ) * (1-U)
  have em : M = M * A (.inr false) + M * A (.inr true) := by
    have h : M*L=0 := by
      simp only [M,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hl,sub_self,Matrix.mul_zero]
    exact (by simpa only [Matrix.mul_add,h,zero_add,Matrix.mul_one] using
      (congrArg (fun N => M*N) hm).symm)
  change Letter M ∈ DefectIdeal P ⊔ DefectIdeal R
  rw [em,letter_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (letter_mem R _ (by rw [Matrix.mul_assoc,hs,Matrix.mul_zero])))
    (Ideal.mem_sup_left (letter_mem P _ (by rw [Matrix.mul_assoc,ht,Matrix.mul_zero])))


end LocalPolynomialInterpolation
