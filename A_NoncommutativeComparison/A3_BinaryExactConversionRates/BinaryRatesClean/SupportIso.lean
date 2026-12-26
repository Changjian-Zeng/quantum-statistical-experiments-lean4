import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I]

theorem iso_card_le {D : Type} [Fintype D] [DecidableEq D] {A : Matrix I D ℂ}
    (ha : Aᴴ*A = 1) : Fintype.card D ≤ Fintype.card I := by
  have h := (rank_mul_le_right Aᴴ A).trans (rank_le_card_height A)
  rwa [ha,rank_one] at h

variable [DecidableEq I]

theorem diagonal_iso (w : I → ℂ) (hw : ∀ i, w i * w i = w i) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (B : Matrix I D ℂ),
      Bᴴ*B = 1 ∧ B*Bᴴ = diagonal w := by
  classical
  let D := {i // w i = 1}
  let B : Matrix I D ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  refine ⟨D,inferInstance,inferInstance,B,?_,?_⟩
  · ext a b : 1
    rw [Matrix.mul_apply, Finset.sum_eq_single a.val]
    · simp [B, Matrix.one_apply,Subtype.val_inj]
    · intro i _ hi
      simp [B,hi]
    · simp
  · ext i j : 1
    rw [Matrix.mul_apply]
    by_cases h : w i = 1
    · let a : D := ⟨i,h⟩
      rw [Finset.sum_eq_single a]
      · simp [B,a,Matrix.diagonal_apply,h,eq_comm]
      · intro b _ hb
        have e : i ≠ b.val := fun eq => hb (Subtype.ext eq.symm)
        simp [B,e]
      · simp
    · have z : w i = 0 := by
        by_contra hn
        exact h (mul_left_cancel₀ hn ((hw i).trans (mul_one (w i)).symm))
      rw [Finset.sum_eq_zero]
      · simp [Matrix.diagonal_apply,z]
      intro b _
      have e : i ≠ b.val := fun eq => h ((congrArg w eq).trans b.property)
      simp [B,e]

theorem projection_iso {P : Sq I} (hh : P.IsHermitian) (hi : P*P = P) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Matrix I D ℂ),
      Aᴴ*A = 1 ∧ A*Aᴴ = P := by
  let U : Sq I := hh.eigenvectorUnitary
  let w := fun i => (hh.eigenvalues i : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hV : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hP : P = U * diagonal w * Uᴴ := hh.spectral_theorem
  have diag : Uᴴ * P * U = diagonal w := by
    rw [hP,← Matrix.mul_assoc,← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_assoc,hU,
      Matrix.mul_one]
  have idem : diagonal w * diagonal w = diagonal w := by
    rw [← diag, Matrix.mul_assoc, Matrix.mul_assoc Uᴴ P U, ← Matrix.mul_assoc U Uᴴ, hV, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, hi, Matrix.mul_assoc]
  have hw (i : I) : w i * w i = w i := by
    rw [diagonal_mul_diagonal] at idem
    simpa using congrArg (fun A : Sq I => A i i) idem
  obtain ⟨D,fd,dd,B,hB,hW⟩ := diagonal_iso w hw
  refine ⟨D,fd,dd,U*B,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul,hB]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U B,hW,← hP]

end WordFixed

#print axioms WordFixed.iso_card_le
#print axioms WordFixed.diagonal_iso
#print axioms WordFixed.projection_iso
