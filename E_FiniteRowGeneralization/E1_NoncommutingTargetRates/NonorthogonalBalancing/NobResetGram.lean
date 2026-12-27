import NobResetIndex

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D S C : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] [Fintype C]
  {m : ℕ}

def resetTerm (s : Finset (Fin m)) (K : Matrix (s → D) S ℂ) (u : s → D) :
    Matrix (Fin m → D) ((Fin m → D) × S) ℂ :=
  (resetBlock K u ⊗ₖ (1:Sq (OtherSlots s D))).submatrix (resetOrd s) (resetBoth s)

omit [Fintype S] [DecidableEq S] in
theorem reset_cross (s : Finset (Fin m)) (K : Matrix (s → D) S ℂ) (u v : s → D) :
    (resetTerm s K u)ᴴ * resetTerm s K v =
      (((resetBlock K u)ᴴ * resetBlock K v) ⊗ₖ (1:Sq (OtherSlots s D))).submatrix
        (resetBoth s) (resetBoth s) := by
  unfold resetTerm
  rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
    ← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]

omit [Fintype S] in
theorem reset_effect (s : Finset (Fin m)) (K : C → Matrix (s → D) S ℂ)
    (hk : ∑ c, (K c)ᴴ * K c = 1) (A : Sq (s → D)) :
    (∑ c, ∑ u, ∑ v, A u v • ((resetTerm s (K c) u)ᴴ * resetTerm s (K c) v)) =
      slotEmbed s A ⊗ₖ (1:Sq S) := by
  rw [← reset_slot_formula s,← reset_block_gram K hk]
  ext x y
  simp only [reset_cross,Matrix.sum_apply,submatrix_apply,Matrix.smul_apply,kroneckerMap_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc]

omit [Fintype S] in
theorem reset_identity (s : Finset (Fin m)) (K : C → Matrix (s → D) S ℂ)
    (hk : ∑ c, (K c)ᴴ * K c = 1) :
    (∑ c, ∑ u, (resetTerm s (K c) u)ᴴ * resetTerm s (K c) u) = 1 := by
  have h := reset_effect s K hk 1
  rw [← reset_slot_formula s,one_kronecker_one,one_kronecker_one] at h
  have e : (1:Sq (((s → D) × S) × OtherSlots s D)).submatrix
      (resetBoth s) (resetBoth s) = 1 := by
    ext x y
    simp [Matrix.one_apply]
  simpa only [e,Matrix.one_apply,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,
    mem_univ,ite_true] using h

omit [Fintype D] [Fintype S] [DecidableEq S] in
theorem reset_slice (s : Finset (Fin m)) (K : Matrix (s → D) S ℂ)
    (u : s → D) (t : S) :
    (resetTerm s K u).submatrix id (fun w => (w,t)) =
      slotEmbed s (of fun a b => if b = u then K a t else 0) := by
  ext x y
  change (if (resetOrd s y).1 = u then K (resetOrd s x).1 t else 0) *
    (1:Sq (OtherSlots s D)) (resetOrd s x).2 (resetOrd s y).2 = _
  simp only [Matrix.one_apply,reset_other_eq,slotEmbed,Matrix.of_apply,mul_ite,mul_one,mul_zero]
  rfl

omit [Fintype D] [Fintype S] [DecidableEq S] in
theorem reset_degree (s : Finset (Fin m)) {g : ℕ} (h : s.card ≤ g)
    (K : Matrix (s → D) S ℂ) (u : s → D) :
    slotDegree g (resetTerm s K u) := by
  intro t
  rw [reset_slice]
  exact Submodule.subset_span ⟨s,h,_,rfl⟩

end NonorthogonalBalancing
