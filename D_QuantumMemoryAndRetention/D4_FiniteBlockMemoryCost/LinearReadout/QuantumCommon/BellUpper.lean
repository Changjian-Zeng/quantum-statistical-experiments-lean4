import QuantumCommon.BellBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β]
    [Fintype σ] [Nonempty σ]

/-- A common orthogonal grouping of rank-one expansions bounds the
memory by the number of labels, independent of the number of groups. -/
theorem orthogonal_families_upper (Y : σ → Matrix ι ι ℂ)
    (hy : ∀ i, (Y i).PosSemidef)
    (v : β → σ → ι → ℂ) (c : ℂ)
    (hv : ∀ b t, b ≠ t → ∀ i j, star (v b i) ⬝ᵥ v t j = 0)
    (hs : ∀ i, Y i = c • (∑ b, vecProj (v b i))) :
    ViaMemory (Fintype.card σ) Y Y := by
  let e := Fintype.equivFin ι
  let X := fun i => reindex e e (Y i)
  let w := fun b i => v b i ∘ e.symm
  have hx (i) : (X i).PosSemidef := (hy i).submatrix e.symm
  have hw (b t) (h : b ≠ t) (i j) : star (w b i) ⬝ᵥ w t j = 0 := by
    exact (e.symm.sum_comp (fun x => star (v b i x) * v t j x)).trans (hv b t h i j)
  have he (i) : X i = c • (∑ b, vecProj (w b i)) := by
    unfold X
    rw [hs]
    ext x y
    simp only [reindex_apply,submatrix_apply,Matrix.smul_apply,Matrix.sum_apply]
    rfl
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_pos.ne'⟩
  rw [memory_rank_iff,rankExact_reindex e,← memory_rank_iff]
  exact (block_memory_iff Fintype.card_pos hx).mpr
    (fun _ h => bell_block_bound hx w c hw he h)

end QuantumCommon
