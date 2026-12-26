import QuantumSpectral.TensorTests
import QuantumSpectral.TraceSum

/-! Positive tests characterize matrix order, including singular inputs. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

theorem expectation_positive {m : ℕ} {X T : Space m}
    (hx : X.PosSemidef) (ht : T.PosSemidef) : 0 ≤ expectation X T :=
  trace_pair hx ht

private theorem rank_one_expectation {m : ℕ} (Z : Space m) (v : Fin m → ℂ) :
    expectation Z (vecMulVec v (star v)) = (star v ⬝ᵥ (Z *ᵥ v)).re := by
  rw [expectation, Matrix.mul_vecMulVec]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem test_order {m : ℕ} {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    X ≤ Y ↔ ∀ T : Space m, T.PosSemidef → expectation X T ≤ expectation Y T := by
  rw [Matrix.le_iff]
  constructor
  · intro h T ht
    have p := trace_pair h ht
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at p
    exact p
  · intro h
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hy.isHermitian.sub hx.isHermitian, fun v => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Complex.le_def]
    have e := h _ (posSemidef_vecMulVec_self_star v)
    rw [rank_one_expectation, rank_one_expectation] at e
    exact ⟨e, (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg v)).2.symm.trans
      (Complex.nonneg_iff.mp (hy.dotProduct_mulVec_nonneg v)).2⟩

end QuantumSpectral
