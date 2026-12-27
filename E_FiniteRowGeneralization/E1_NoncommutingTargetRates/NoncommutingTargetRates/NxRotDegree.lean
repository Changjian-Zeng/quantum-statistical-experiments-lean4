import NxRotBase
import NxHighTest
import NxHighDegree

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

variable {s n : ℕ} {S : Finset (Fin m)}

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] in
theorem HighSplit.frame (u : HighSplit S s n) (A : Matrix D I ℂ) :
    FrameWord m A = (FrameWord s A ⊗ₖ FrameWord n A).submatrix (u.word D) (u.word I) := by
  ext x y
  change (∏ i, A (x i) (y i)) = _
  rw [← Equiv.prod_comp u.e (fun i => A (x i) (y i)),Fintype.prod_sum_type]
  rfl

omit [Fintype D] in
theorem rot_local (u : HighSplit S s n) (A : Matrix D I ℂ) (ha : A*Aᴴ = 1)
    (H : Sq (Fin s → I)) :
    FrameWord m A * (H ⊗ₖ (1:Sq (Fin n → I))).submatrix (u.word I) (u.word I) *
      (FrameWord m A)ᴴ =
    ((FrameWord s A * H * (FrameWord s A)ᴴ) ⊗ₖ (1:Sq (Fin n → D))).submatrix
      (u.word D) (u.word D) := by
  have hh : FrameWord n A * (FrameWord n A)ᴴ = 1 := by
    rw [word_frame_star,word_frame_mul,ha]
    exact tensorPowerMat_one n
  rw [u.frame A,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,hh]

omit [Fintype D] in
theorem rot_degree (A : Matrix D I ℂ) (ha : A*Aᴴ = 1) {M : Sq (Fin m → I)}
    (h : M ∈ degreeSpace I m g) :
    FrameWord m A * M * (FrameWord m A)ᴴ ∈ degreeSpace D m g := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨S,hs,hS⟩ := h
    obtain ⟨u⟩ := high_split S rfl rfl
    obtain ⟨H,hH⟩ := u.embed ((degree_slots S M).mpr hS)
    rw [hH,rot_local u A ha]
    have he : (1:Sq (Fin (m-S.card) → D)) ∈ degreeSpace D (m-S.card) 0 := by
      rw [← slotEmbed_one (D:=D) (∅ : Finset (Fin (m-S.card)))]
      exact slotEmbed_mem (D:=D) (∅ : Finset (Fin (m-S.card))) (by simp) 1
    refine Submodule.span_mono ?_ (u.degree (FrameWord S.card A * H * (FrameWord S.card A)ᴴ) he)
    rintro X ⟨J,hJ,hX⟩
    exact ⟨J,hJ.trans hs,hX⟩
  | zero =>
    rw [Matrix.mul_zero,Matrix.zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Submodule.smul_mem _ _ hx

end NoncommutingTargetRates
