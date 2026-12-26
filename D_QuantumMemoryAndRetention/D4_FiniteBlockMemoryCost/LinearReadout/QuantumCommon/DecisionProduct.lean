import QuantumCommon.ReadoutBinary
import QuantumCommon.EffectTensor
import QuantumCommon.SignedTest

/-! Adjoining an independent test and discarding its quantum output. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {F G T : Type} [Fintype F] [Fintype G] [Fintype T] [DecidableEq F] [DecidableEq G]

omit [Fintype F] [DecidableEq F] [DecidableEq G] in
private theorem decision_row_sum (A : Matrix (Fin 2) F ℂ) (R : Matrix G G ℂ) :
    ∑ g, (extendRow A (R g))ᴴ * extendRow A (R g) = (Aᴴ * A) ⊗ₖ (Rᴴ * R) := by
  simp_rw [extendRow_sq]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply, kronecker_apply, vecMulVec_apply, Pi.star_apply, ← Finset.mul_sum]
  rfl

omit [DecidableEq F] [DecidableEq G] in
private theorem decision_row_apply (A : Matrix (Fin 2) F ℂ) (R : Matrix G G ℂ)
    (P : Matrix F F ℂ) (S : Matrix G G ℂ) :
    ∑ g, extendRow A (R g) * (P ⊗ₖ S) * (extendRow A (R g))ᴴ =
      (Rᴴ * R * S).trace • (A * P * Aᴴ) := by
  have h (g : G) (i j : Fin 2) :
      (extendRow A (R g) * (P ⊗ₖ S) * (extendRow A (R g))ᴴ) i j =
        ((A * P * Aᴴ) ⊗ₖ (R * S * Rᴴ)) (i,g) (j,g) := by
    rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker]
    rfl
  have he : (R * S * Rᴴ).trace = (Rᴴ * R * S).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sum_apply, h, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [← he, mul_comm]
  rfl

theorem decision_product (A : T → Matrix (Fin 2) F ℂ) (ha : ∑ t, (A t)ᴴ * A t = 1)
    (E : Fin 3 → Matrix G G ℂ) (he : ∀ r, (E r).PosSemidef) (hs : ∑ r, E r = 1) :
    ∃ B : Fin 3 × T × G → Matrix (Fin 2) (F × G) ℂ,
      (∑ l, (B l)ᴴ * B l = 1) ∧ ∀ (P : Matrix F F ℂ) (S : Matrix G G ℂ),
        S.PosSemidef → ∀ r t, (∑ g, B (r,t,g) * (P ⊗ₖ S) * (B (r,t,g))ᴴ) =
          (testRow E S r : ℂ) • (A t * P * (A t)ᴴ) := by
  let R := fun r => CFC.sqrt (E r)
  have hr (r) : (R r)ᴴ * R r = E r := by
    unfold R
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E r))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (he r).nonneg
  refine ⟨fun l => extendRow (A l.2.1) (R l.1 l.2.2), ?_, fun P S hS r t => ?_⟩
  · simp only [Fintype.sum_prod_type, decision_row_sum, hr]
    have h : (∑ r, ∑ t, ((A t)ᴴ * A t) ⊗ₖ E r) =
        (∑ t, (A t)ᴴ * A t) ⊗ₖ (∑ r, E r) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum, Finset.sum_mul]
    rw [h, ha, hs, one_kronecker_one]
  · have htr : (E r * S).trace = (testRow E S r : ℂ) :=
      Complex.ext rfl (Complex.le_def.mp (positive_trace_product (he r) hS).1).2.symm
    exact (decision_row_apply (A t) (R r) P S).trans (by rw [hr, htr])

end QuantumCommon
