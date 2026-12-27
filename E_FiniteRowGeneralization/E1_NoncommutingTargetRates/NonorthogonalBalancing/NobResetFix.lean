import NobResetGram

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D S T : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] {m : ℕ}

omit [DecidableEq D] in
theorem reset_pow_mul {A : Type} [Fintype A] [DecidableEq A] (P Q : Sq D) :
    resetPow (A := A) P * resetPow Q = resetPow (P * Q) := by
  ext x y
  simp only [resetPow,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

omit [DecidableEq S] in
theorem reset_fix (s : Finset (Fin m)) (K : Matrix (s → D) S ℂ) (u : s → D)
    (P : Sq D) (Q : Sq S) (hp : P * P = P) (h : resetPow (A := ↥s) P * K * Q = K * Q) :
    Tens m P * resetTerm s K u * (Tens m P ⊗ₖ Q) =
      resetTerm s K u * (Tens m P ⊗ₖ Q) := by
  rw [reset_both_pow s,reset_ord_pow s]
  unfold resetTerm
  rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,reset_pow_mul,hp,reset_block_fix K u _ _ h]

theorem reset_build (m g : ℕ) (P : T → Sq D) (Q : T → Sq S) (hp : ∀ i, P i * P i = P i)
    (data : ∀ j : SlotSets m (2*g), ∃ (C : Type) (_ : Fintype C)
      (K : C → Matrix (j.val → D) S ℂ), (∑ c, (K c)ᴴ * K c = 1) ∧
        ∀ c i, resetPow (A := ↥j.val) (P i) * K c * Q i = K c * Q i) :
    ∃ (C : SlotSets m (2*g) → Type) (_ : ∀ j, Fintype (C j))
      (R : ∀ j, C j → (j.val → D) → Matrix (Fin m → D) ((Fin m → D) × S) ℂ),
      (∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1) ∧
      (∀ j (A : Sq (j.val → D)), (∑ c, ∑ u, ∑ v, A u v • ((R j c u)ᴴ * R j c v)) =
        slotEmbed j.val A ⊗ₖ (1:Sq S)) ∧
      (∀ j c u, slotDegree (2*g) (R j c u)) ∧
      ∀ j c u i, Tens m (P i) * R j c u * (Tens m (P i) ⊗ₖ Q i) =
        R j c u * (Tens m (P i) ⊗ₖ Q i) := by
  choose C e K hK hk using data
  let inst : ∀ j, Fintype (C j) := e
  exact ⟨C,e,fun j c => resetTerm j.val (K j c),fun j => reset_identity _ _ (hK j),
    fun j A => reset_effect _ _ (hK j) A,fun j c u => reset_degree _ j.property _ _,
    fun j c u i => reset_fix _ _ _ _ _ (hp i) (hk j c i)⟩

end NonorthogonalBalancing
