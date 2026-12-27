import NcLift

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q] in
theorem inset_star (Q : Type) (A : Sq U) : (Inset Q A)ᴴ = Inset Q Aᴴ := by
  simp only [fromBlocks_conjTranspose,conjTranspose_zero]

omit [Fintype U] [DecidableEq Q] in
theorem pull_star (h : U) (A : Sq (U ⊕ Q)) : PullU h Aᴴ = (PullU h A)ᴴ := by
  dsimp only
  rw [conjTranspose_add,conjTranspose_smul,conjTranspose_submatrix,conjTranspose_single,star_one,
    ← trace_conjTranspose,conjTranspose_submatrix]

omit [Fintype U] [DecidableEq Q] in
theorem pull_inset (Q : Type) [Fintype Q] (h : U) (A : Sq U) :
    PullU h (Inset Q A) = A := by
  change A + trace (0 : Sq Q) • single h h (1 : ℂ) = A
  rw [trace_zero,zero_smul,add_zero]

omit [DecidableEq U] [DecidableEq Q] in
theorem inset_trace (Q : Type) [Fintype Q] (A : Sq U) : (Inset Q A).trace = A.trace := by
  simp [trace,Matrix.diag,Fintype.sum_sum_type]

omit [DecidableEq Q] in
theorem pull_trace (h : U) (A : Sq (U ⊕ Q)) : (PullU h A).trace = A.trace := by
  have ht : trace (single h h (1:ℂ)) = 1 := by
    simp [trace,Matrix.diag,Matrix.single_apply]
  dsimp only
  rw [trace_add,trace_smul,ht,smul_eq_mul,mul_one]
  simp only [trace,Matrix.diag,submatrix_apply,Fintype.sum_sum_type]

omit [DecidableEq Q] in
theorem lift_apply (h : U) (C : Sq U →ₗ[ℂ] Sq U) (A : Sq (U ⊕ Q)) :
    LiftMap Q h C A = Inset Q (C (PullU h A)) + (C (MixU U)).trace • (A - Inset Q (PullU h A)) :=
  rfl

omit [DecidableEq Q] in
theorem lift_restrict (Q : Type) [Fintype Q] (h : U) (C : Sq U →ₗ[ℂ] Sq U) (A : Sq U) :
    LiftMap Q h C (Inset Q A) = Inset Q (C A) := by
  rw [lift_apply,pull_inset,sub_self,smul_zero,add_zero]

omit [DecidableEq Q] in
theorem lift_trace (h : U) (C : Sq U →ₗ[ℂ] Sq U) (A : Sq (U ⊕ Q)) :
    (LiftMap Q h C A).trace = (C (PullU h A)).trace := by
  rw [lift_apply,trace_add,inset_trace,trace_smul,trace_sub,inset_trace,pull_trace,
    sub_self,smul_zero,add_zero]

omit [DecidableEq Q] in
theorem lift_tp (h : U) (C : Sq U →ₗ[ℂ] Sq U) (ht : ∀ A, (C A).trace = A.trace)
    (A : Sq (U ⊕ Q)) : (LiftMap Q h C A).trace = A.trace := by
  rw [lift_trace,ht,pull_trace]

omit [DecidableEq Q] in
theorem lift_identity (Q : Type) [Fintype Q] (h : U) :
    LiftMap Q h LinearMap.id = LinearMap.id := by
  let _ : Nonempty U := ⟨h⟩
  have he : (MixU U).trace = 1 := by
    rw [trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')]
  apply LinearMap.ext
  intro A
  rw [lift_apply,LinearMap.id_apply,LinearMap.id_apply,he,one_smul,LinearMap.id_apply,
    add_sub_cancel]

omit [DecidableEq Q] in
theorem lift_star (h : U) (C : Sq U →ₗ[ℂ] Sq U) (hc : ∀ A, C Aᴴ = (C A)ᴴ)
    (A : Sq (U ⊕ Q)) : LiftMap Q h C Aᴴ = (LiftMap Q h C A)ᴴ := by
  have he : (MixU U)ᴴ = MixU U := by simp
  conv_rhs =>
    rw [lift_apply,conjTranspose_add,conjTranspose_smul,conjTranspose_sub,
      inset_star,inset_star,← trace_conjTranspose,← hc (MixU U),he]
  rw [lift_apply,pull_star,hc]

end NoncommutingTargetRates
