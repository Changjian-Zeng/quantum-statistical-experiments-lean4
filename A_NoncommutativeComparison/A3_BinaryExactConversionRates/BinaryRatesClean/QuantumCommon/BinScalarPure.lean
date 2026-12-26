import QuantumCommon.BinScalar
import QuantumCommon.BinPure

/-! For a diagonal first state and a pure second state the compression
criterion is an order of real weighted sums. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1100000

variable {I G : Type} [Fintype I] [Fintype G]

theorem binScalar_order {a : I → ℝ} {b : G → ℝ} (u : I → ℂ) (v : G → ℂ) :
    (binEval (binEffects (binScalarColumn u)) a -
      binEval (binEffects (binScalarColumn v)) b).PosSemidef ↔
    (∑ i, b i * (star (v i)*v i).re) ≤ ∑ i, a i * (star (u i)*u i).re := by
  have hp (M : Sq Unit) : M.PosSemidef ↔ 0 ≤ M () () := by
    refine ⟨fun h => h.diag_nonneg, fun h => ?_⟩
    have he : M = M () () • (1 : Sq Unit) := by
      ext i j : 1
      cases i
      cases j
      simp
    exact he.symm ▸ (show (M () () • (1 : Sq Unit)).PosSemidef from
      Matrix.PosSemidef.one.smul h)
  rw [hp, Matrix.sub_apply, binScalar_eval, binScalar_eval, sub_nonneg]
  constructor <;> intro h <;> exact_mod_cast h

variable [DecidableEq I] [DecidableEq G] {x : I → ℝ} {y : G → ℝ} {u : I → ℂ} {v : G → ℂ}

theorem binScalar_necessary (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : Exact ![realDiag x,vecProj u] ![realDiag y,vecProj v]) (t : ℝ) (ht : 0 < t) :
    (∑ i, (y i+t)⁻¹ * (star (v i)*v i).re) ≤
      ∑ i, (x i+t)⁻¹ * (star (u i)*u i).re := by
  rw [← binScalar_proj u, ← binScalar_proj v] at h
  have he := binPure (realDiag_pos hx).posSemidef (realDiag_pos hy).posSemidef
    (binScalar_gram hu) (binScalar_gram hv) h t ht
  rwa [binScalar_resolvent _ hx ht, binScalar_resolvent _ hy ht, binScalar_order] at he

theorem binScalar_iff (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (tx : ∑ i, x i = 1) (ty : ∑ i, y i = 1)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    Exact ![realDiag x,vecProj u] ![realDiag y,vecProj v] ↔
    ∀ t : ℝ, 0 < t → (∑ i, (y i+t)⁻¹ * (star (v i)*v i).re) ≤
      ∑ i, (x i+t)⁻¹ * (star (u i)*u i).re := by
  refine ⟨binScalar_necessary hx hy hu hv, fun h => ?_⟩
  have hs : IsQuantumState (realDiag x) := by
    refine ⟨(realDiag_pos hx).posSemidef, ?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, tx, Complex.ofReal_one]
  have ht : IsQuantumState (realDiag y) := by
    refine ⟨(realDiag_pos hy).posSemidef, ?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, ty, Complex.ofReal_one]
  rw [← binScalar_proj u, ← binScalar_proj v]
  apply (binPure_iff hs ht (binScalar_gram hu) (binScalar_gram hv)).mpr
  intro t ht'
  rw [binScalar_resolvent _ hx ht', binScalar_resolvent _ hy ht', binScalar_order]
  exact h t ht'

end QuantumCommon
