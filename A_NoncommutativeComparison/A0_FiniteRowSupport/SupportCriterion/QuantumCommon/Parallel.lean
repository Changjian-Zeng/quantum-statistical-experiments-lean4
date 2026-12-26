import QuantumCommon.Core

/-! Independent copies of a single channel, with no extra assumption on the
input or output matrices. At n = 0 the empty Kraus word acts on a singleton. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

private def parallelMat {ι ο : Type} {n : ℕ} (A : Fin n → Matrix ι ο ℂ) :
    Matrix (Fin n → ι) (Fin n → ο) ℂ :=
  Matrix.of fun x y => ∏ t, A t (x t) (y t)

private theorem parallel_mul {ι κ ο : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (A : Fin n → Matrix ι κ ℂ) (B : Fin n → Matrix κ ο ℂ) :
    parallelMat A * parallelMat B = parallelMat (fun t => A t * B t) := by
  ext x y
  simp only [parallelMat, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A t (x t) j * B t j (y t))).symm

private theorem parallel_conj {ι ο : Type} {n : ℕ} (A : Fin n → Matrix ι ο ℂ) :
    (parallelMat A)ᴴ = parallelMat (fun t => (A t)ᴴ) := by
  ext x y
  simp only [parallelMat, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_prod]

private theorem parallel_sum {ι τ : Type} [Fintype τ] [DecidableEq τ]
    (A : τ → Matrix ι ι ℂ) (n : ℕ) :
    ∑ w : Fin n → τ, parallelMat (fun t => A (w t)) = tensorPowerMat (∑ i, A i) n := by
  ext x y
  simp only [Matrix.sum_apply, parallelMat, Matrix.of_apply, tensorPowerMat_apply]
  exact (Fintype.prod_sum (fun t j => A j (x t) (y t))).symm

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- All tensor words in the Kraus family, with their finite index re-enumerated. -/
def parallelChannel (Φ : CPTPMap ι ο) (n : ℕ) : CPTPMap (Fin n → ι) (Fin n → ο) where
  krausLen := Fintype.card (Fin n → Fin Φ.krausLen)
  kraus := fun k => parallelMat (fun t =>
    Φ.kraus ((Fintype.equivFin (Fin n → Fin Φ.krausLen)).symm k t))
  trace_preserving := by
    rw [← (Fintype.equivFin (Fin n → Fin Φ.krausLen)).sum_comp]
    simp only [Equiv.symm_apply_apply, parallel_conj, parallel_mul]
    rw [parallel_sum (fun i => (Φ.kraus i)ᴴ * Φ.kraus i), Φ.trace_preserving, tensorPowerMat_one]

theorem parallel_apply (Φ : CPTPMap ι ο) (X : Matrix ι ι ℂ) (n : ℕ) :
    (parallelChannel Φ n).apply (tensorPowerMat X n) = tensorPowerMat (Φ.apply X) n := by
  have h : tensorPowerMat X n = parallelMat (fun _ : Fin n => X) := rfl
  rw [h]
  change ∑ r : Fin (Fintype.card (Fin n → Fin Φ.krausLen)), _ = _
  rw [← (Fintype.equivFin (Fin n → Fin Φ.krausLen)).sum_comp]
  simp only [parallelChannel, Equiv.symm_apply_apply, parallel_conj, parallel_mul]
  exact parallel_sum (fun i => Φ.kraus i * X * (Φ.kraus i)ᴴ) n

/-- The same channel on each copy works for every row simultaneously. -/
theorem exact_power {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : Exact X Y) (n : ℕ) :
    Exact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) n) := by
  obtain ⟨Φ,hΦ⟩ := h
  exact ⟨parallelChannel Φ n, fun i => by rw [parallel_apply, hΦ]⟩

end QuantumCommon
