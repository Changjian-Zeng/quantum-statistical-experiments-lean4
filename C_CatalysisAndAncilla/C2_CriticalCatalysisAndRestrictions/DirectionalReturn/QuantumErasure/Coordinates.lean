import BlockDiagMemory.Basic

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Concatenate two preparations, retaining different column types. -/
def joinPrep (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) : Matrix ι (α ⊕ β) ℂ :=
  Matrix.of fun i => Sum.elim (A i) (B i)

omit [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem compress_blocks (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (P : Matrix ι ι ℂ) :
    (joinPrep A B)ᴴ * P * joinPrep A B =
    fromBlocks (Aᴴ * P * A) (Aᴴ * P * B) (Bᴴ * P * A) (Bᴴ * P * B) := by
  ext (i|i) (j|j) <;> simp [joinPrep, Matrix.mul_apply]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem prep_blocks (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) :
    (joinPrep A B)ᴴ * joinPrep A B =
    fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B) := by
  simpa using compress_blocks A B 1

omit [DecidableEq ι] [DecidableEq α] in
theorem outcome_trace (A : Matrix ι α ℂ) (P : Matrix ι ι ℂ) :
    (P * (A * Aᴴ)).trace = (Aᴴ * P * A).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]

omit [DecidableEq ι] [DecidableEq α] in
/-- A PSD effect with zero outcome probability annihilates the entire preparation. -/
theorem kill_of_no_error (A : Matrix ι α ℂ) {P : Matrix ι ι ℂ} (hp : P.PosSemidef)
    (hz : (P * (A * Aᴴ)).trace = 0) : P * A = 0 := by
  rw [outcome_trace, (hp.conjTranspose_mul_mul_same A).trace_eq_zero_iff,
      Matrix.mul_assoc] at hz
  ext i j
  have he : P *ᵥ (fun k => A k j) = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    exact congrArg (fun M : Matrix α α ℂ => M j j) hz
  exact congrFun he i

theorem prep_factor {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    CFC.sqrt X * (CFC.sqrt X)ᴴ = X := by
  have h : (CFC.sqrt X)ᴴ = CFC.sqrt X := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)
  rw [h, CFC.sqrt_mul_sqrt_self X hX.nonneg]

/-- Failure Gram after absorbing the source weights into the preparation columns. -/
def FailureGram (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (p q : ℝ) : Prop :=
  ∃ L : Matrix α α ℂ, ∃ R : Matrix β β ℂ,
    (Aᴴ * A - L).PosSemidef ∧ (Bᴴ * B - R).PosSemidef ∧
    (fromBlocks L (Aᴴ * B) (Aᴴ * B)ᴴ R).PosSemidef ∧
    L.trace.re ≤ p ∧ R.trace.re ≤ q

/-- Readout labels are success on row zero, failure, and success on row one. -/
def Converts (X Y : Matrix ι ι ℂ) (p q : ℝ) : Prop :=
  ∃ Φ : CPTPMap ι (Fin 3),
    Φ.apply X = diagonal ![1 - (p : ℂ), (p : ℂ), 0] ∧
    Φ.apply Y = diagonal ![0, (q : ℂ), 1 - (q : ℂ)]

omit [DecidableEq α] [DecidableEq β] in
/-- Mathematical core of the no-error constraint on the off-diagonal block. -/
theorem to_failure_gram (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (p q : ℝ)
    (E : Fin 3 → Matrix ι ι ℂ) (he : ∀ k, (E k).PosSemidef) (hs : ∑ k, E k = 1)
    (hx : ∀ k, (E k * (A * Aᴴ)).trace = ![1 - (p : ℂ), (p : ℂ), 0] k)
    (hy : ∀ k, (E k * (B * Bᴴ)).trace = ![0, (q : ℂ), 1 - (q : ℂ)] k) :
    FailureGram A B p q := by
  rw [Fin.sum_univ_three] at hs
  have za : E 2 * A = 0 := kill_of_no_error A (he 2) (hx 2)
  have zb : E 0 * B = 0 := kill_of_no_error B (he 0) (hy 0)
  have za' : Aᴴ * E 2 = 0 := by
    simpa only [conjTranspose_mul, (he 2).isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose za
  have abc : Aᴴ * E 1 * B = Aᴴ * B := by
    have h := congrArg (fun M : Matrix ι ι ℂ => Aᴴ * M * B) hs
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, za', zero_mul,
      Matrix.mul_assoc Aᴴ (E 0) B, zb, Matrix.mul_zero, add_zero, zero_add] using h
  have bac : Bᴴ * E 1 * A = (Aᴴ * B)ᴴ := by
    rw [← abc, conjTranspose_mul, conjTranspose_mul, (he 1).isHermitian.eq,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨Aᴴ * E 1 * A, Bᴴ * E 1 * B, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun M : Matrix ι ι ℂ => Aᴴ * M * A) hs
    have h' : Aᴴ * E 0 * A + Aᴴ * E 1 * A = Aᴴ * A := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, za', zero_mul, add_zero] using h
    rw [← h', add_sub_cancel_right]
    exact (he 0).conjTranspose_mul_mul_same A
  · have h := congrArg (fun M : Matrix ι ι ℂ => Bᴴ * M * B) hs
    have h' : Bᴴ * E 1 * B + Bᴴ * E 2 * B = Bᴴ * B := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
         Matrix.mul_assoc Bᴴ (E 0) B, zb, Matrix.mul_zero, zero_add] using h
    rw [← h', add_sub_cancel_left]
    exact (he 2).conjTranspose_mul_mul_same B
  · have h := (he 1).conjTranspose_mul_mul_same (joinPrep A B)
    rwa [compress_blocks, abc, bac] at h
  · rw [← outcome_trace, hx]
    exact le_refl _
  · rw [← outcome_trace, hy]
    exact le_refl _

end QuantumErasure
