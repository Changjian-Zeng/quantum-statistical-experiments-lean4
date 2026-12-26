import BlockDiagMemory.Basic

/-!
# Exact conversions under changes of indexing

The same family of Kraus matrices, reindexed once on input and output,
serves all rows. No assumption of invertibility, validity of the input rows,
or positivity of dimensions is needed for this transport.
-/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

section Transport

variable {I J I' J' H : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- Change input and output coordinates of one physical channel. -/
def relabel (e : I' ≃ I) (f : J' ≃ J) (Φ : CPTPMap I J) : CPTPMap I' J' where
  krausLen := Φ.krausLen
  kraus := fun k => (Φ.kraus k).submatrix f e
  trace_preserving := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    have h := congrArg (fun M : Matrix I I ℂ => M.submatrix e e) Φ.trace_preserving
    rw [submatrix_one_equiv] at h
    rw [← h]
    ext i j
    simp only [Matrix.sum_apply, submatrix_apply]

theorem relabel_apply (e : I' ≃ I) (f : J' ≃ J) (Φ : CPTPMap I J) (A : Matrix I I ℂ) :
    (relabel e f Φ).apply (A.submatrix e e) = (Φ.apply A).submatrix f f := by
  simp only [CPTPMap.apply, CPMap.apply, relabel, conjTranspose_submatrix, submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sum_apply, submatrix_apply]
  rfl

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
private theorem undo (e : I' ≃ I) (A : Matrix I I ℂ) :
    (A.submatrix e e).submatrix e.symm e.symm = A := by
  ext i j
  simp

/-- Existence of a single channel is invariant under independent bijections on
the source and target bases. -/
theorem common_relabel_iff (e : I' ≃ I) (f : J' ≃ J)
    (X : H → Matrix I I ℂ) (Y : H → Matrix J J ℂ) :
    (∃ Φ : CPTPMap I J, ∀ i, Φ.apply (X i) = Y i) ↔
    ∃ Ψ : CPTPMap I' J', ∀ i, Ψ.apply ((X i).submatrix e e) = (Y i).submatrix f f := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨relabel e f Φ, fun i => by rw [relabel_apply, hΦ i]⟩
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨relabel e.symm f.symm Ψ, fun i => ?_⟩
    have h := relabel_apply e.symm f.symm Ψ ((X i).submatrix e e)
    rwa [undo, hΨ i, undo] at h

end Transport
end QuantumCommon
