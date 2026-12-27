import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace StateMixtures
open Matrix
open scoped MatrixOrder ComplexOrder

variable {I G L : Type} [Group G] [Fintype G] [Fintype I]
  (p : G →* Equiv.Perm I)

def Invariant (A : Matrix I I ℂ) := ∀ g : G, A.submatrix (p g) (p g) = A

def average (A : Matrix I I ℂ) : Matrix I I ℂ :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, A.submatrix (p g) (p g)

omit [Fintype I] in
theorem average_invariant (A : Matrix I I ℂ) : Invariant p (average p A) := by
  intro h
  rw [average,submatrix_smul]
  apply congrArg (fun A : Matrix I I ℂ => (Fintype.card G : ℝ)⁻¹ • A)
  ext i j
  simp only [submatrix_apply,Matrix.sum_apply]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
  intro g
  change A (p g (p h i)) (p g (p h j)) = A (p (g*h) i) (p (g*h) j)
  rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]

omit [Fintype I] in
theorem average_positive {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    (average p A).PosSemidef := by
  apply PosSemidef.smul _ (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun g _ => (ha.submatrix (p g)).nonneg

theorem trace_average {M : Matrix I I ℂ} (hm : Invariant p M) (A : Matrix I I ℂ) :
    (M * average p A).trace = (M * A).trace := by
  have aux (g : G) : (M * A.submatrix (p g) (p g)).trace = (M * A).trace := by
    have h := Matrix.submatrix_mul_equiv M A (p g) (p g) (p g)
    rw [hm g] at h
    rw [h]
    exact Equiv.sum_comp (p g) fun i => (M*A) i i
  rw [average,Matrix.mul_smul,trace_smul,Matrix.mul_sum,trace_sum]
  simp only [aux,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity) _

variable [DecidableEq I]

omit [Fintype G] in
theorem invariant_sqrt {M : Matrix I I ℂ} (hm : Invariant p M) (hp : M.PosSemidef) :
    Invariant p (CFC.sqrt M) := by
  intro g
  apply Eq.symm
  apply CFC.sqrt_unique
  · rw [Matrix.submatrix_mul_equiv,CFC.sqrt_mul_sqrt_self M hp.nonneg,hm g]
  · exact ((CFC.sqrt_nonneg M).posSemidef.submatrix (p g)).nonneg

/-- Invariant factors alone detect positivity. -/
theorem invariant_test {M : Matrix I I ℂ} (hm : Invariant p M) (hh : M.IsHermitian) :
    M.PosSemidef ↔ ∀ A : Matrix I I ℂ, Invariant p A → 0 ≤ (Aᴴ * M * A).trace := by
  refine ⟨fun h A _ => (h.conjTranspose_mul_mul_same A).trace_nonneg,fun h => ?_⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro x
  let A := vecMulVec x (star x)
  have hp := average_positive p (posSemidef_vecMulVec_self_star x)
  have u := h _ (invariant_sqrt p (average_invariant p A) hp)
  have e : (CFC.sqrt (average p A))ᴴ = CFC.sqrt (average p A) :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [e,trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hp.nonneg,trace_mul_comm,
    trace_average p hm] at u
  simpa only [A,mul_vecMulVec,trace_vecMulVec,dotProduct_comm (M *ᵥ x)] using u

variable [Fintype L]

def orbitGram (B : L → Matrix I I ℂ) (M : Matrix I I ℂ) : Matrix L L ℂ :=
  Matrix.of fun i j => ((B i)ᴴ * M * B j).trace

omit [DecidableEq I] in
theorem gram_eval (B : L → Matrix I I ℂ) (M : Matrix I I ℂ) (z : L → ℂ) :
    star z ⬝ᵥ (orbitGram B M *ᵥ z) =
      ((∑ i, z i • B i)ᴴ * M * (∑ i, z i • B i)).trace := by
  simp only [dotProduct,mulVec,orbitGram,of_apply,Pi.star_apply,conjTranspose_sum,
    conjTranspose_smul,Matrix.sum_mul,trace_sum,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

omit [Fintype L] [DecidableEq I] in
theorem gram_hermitian (B : L → Matrix I I ℂ) {M : Matrix I I ℂ} (hh : M.IsHermitian) :
    (orbitGram B M).IsHermitian := by
  ext i j
  simp only [orbitGram,conjTranspose_apply,of_apply,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose,hh.eq,Matrix.mul_assoc]

/-- The family may be any spanning list of the invariant algebra. -/
theorem orbit_gram_iff {M : Matrix I I ℂ} (hm : Invariant p M) (hh : M.IsHermitian)
    (B : L → Matrix I I ℂ) (span : ∀ A, Invariant p A → ∃ z : L → ℂ, A = ∑ i, z i • B i) :
    M.PosSemidef ↔ (orbitGram B M).PosSemidef := by
  constructor
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg (gram_hermitian B hh)
    intro z
    rw [gram_eval]
    exact (h.conjTranspose_mul_mul_same _).trace_nonneg
  intro h
  rw [invariant_test p hm hh]
  intro A ha
  obtain ⟨z,rfl⟩ := span A ha
  rw [← gram_eval]
  exact h.dotProduct_mulVec_nonneg _

end StateMixtures
