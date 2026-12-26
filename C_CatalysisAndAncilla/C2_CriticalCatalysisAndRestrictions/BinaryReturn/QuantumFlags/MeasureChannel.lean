import QuantumFlags.CommonChannel

/-! A finite measurement followed by preparation, using the same
rank-one Kraus operators for every input. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {I O J : Type}

private def branchOp (A : Matrix I I ℂ) (B : Matrix O O ℂ) (p : I) (q : O) :
    Matrix O I ℂ := Matrix.of fun o i => B o q * A p i

variable [Fintype I] [Fintype O]

private theorem branch_gram (A : Matrix I I ℂ) (B : Matrix O O ℂ) :
    (∑ p, ∑ q, (branchOp A B p q)ᴴ * branchOp A B p q) =
      (Bᴴ * B).trace • (Aᴴ * A) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, branchOp, Matrix.of_apply, star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  ring

private theorem branch_action (A : Matrix I I ℂ) (B : Matrix O O ℂ) (X : Matrix I I ℂ) :
    (∑ p, ∑ q, branchOp A B p q * X * (branchOp A B p q)ᴴ) =
      (X * (Aᴴ * A)).trace • (B * Bᴴ) := by
  rw [Matrix.trace_mul_cycle' X Aᴴ A, ← Matrix.mul_assoc A X Aᴴ]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, branchOp, Matrix.of_apply, star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem sqrt_gram [DecidableEq I] (A : Matrix I I ℂ) (h : A.PosSemidef) :
    (CFC.sqrt A)ᴴ * CFC.sqrt A = A ∧ CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]
  exact ⟨rfl, rfl⟩

/-- One common channel realizes both prescribed mixtures. -/
theorem measure_prepare [DecidableEq I] [DecidableEq O] [Fintype J]
    (E : J → Matrix I I ℂ) (W : J → Matrix O O ℂ)
    (he : ∀ j, (E j).PosSemidef) (hs : ∑ j, E j = 1)
    (hw : ∀ j, (W j).PosSemidef) (ht : ∀ j, (W j).trace = 1)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (l : ∑ j, (X * E j).trace • W j = U)
    (r : ∑ j, (Y * E j).trace • W j = V) : CommonChannel X Y U V := by
  let K := fun z : J × I × O => branchOp (CFC.sqrt (E z.1)) (CFC.sqrt (W z.1)) z.2.1 z.2.2
  have act (Z : Matrix I I ℂ) :
      (∑ z, K z * Z * (K z)ᴴ) = ∑ j, (Z * E j).trace • W j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [K, branch_action, (sqrt_gram (E j) (he j)).1, (sqrt_gram (W j) (hw j)).2]
  refine ⟨J × I × O, inferInstance, K, ?_, (act X).trans l, (act Y).trans r⟩
  rw [Fintype.sum_prod_type, ← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [K, branch_gram, (sqrt_gram (E j) (he j)).1, (sqrt_gram (W j) (hw j)).1,
    ht j, one_smul]

/-- A classical outcome encoded by a basis state. -/
def labelPoint [DecidableEq I] (i : I) : Matrix I I ℂ :=
  diagonal (fun x => if x = i then 1 else 0)

omit [Fintype I] in
theorem point_positive [DecidableEq I] (i : I) : (labelPoint i).PosSemidef := by
  apply PosSemidef.diagonal
  intro x
  by_cases e : x = i <;> simp [e]

theorem point_trace [DecidableEq I] (i : I) : (labelPoint i).trace = 1 := by
  simp [labelPoint, trace_diagonal]

theorem point_mixture [DecidableEq I] (a : I → ℝ) :
    (∑ i, (a i : ℂ) • labelPoint i) = labelState a := by
  ext i j
  by_cases e : i = j <;>
    simp [Matrix.sum_apply, labelPoint, labelState, e]

theorem measure_pair :
    CommonChannel (rho ⊗ₖ rho) (sigma ⊗ₖ sigma) (labelState P) (labelState Q) := by
  apply measure_prepare jointEffect labelPoint effect_positive effects_complete
    point_positive point_trace
  · simp_rw [fun i => (pair_measurement i).1]
    exact point_mixture P
  · simp_rw [fun i => (pair_measurement i).2]
    exact point_mixture Q

end QuantumFlags
