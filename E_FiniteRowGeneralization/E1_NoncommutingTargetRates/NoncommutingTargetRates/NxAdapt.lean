import NxSpectral

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O R : Type} [Fintype D] [Fintype I] [Fintype O] [Fintype R]
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq R]


omit [Fintype D] in
theorem slice_diagonal (w : D → ℂ) (hw : ∀ i, w i = 1 ∨ w i = 0)
    [DecidablePred (fun i => w i = 1)] :
    let e := Equiv.sumCompl (fun i => w i = 1)
    (diagonal w).submatrix e e = FloorP {i // w i = 1} {i // ¬ w i = 1} := by
  intro e
  ext x y
  simp only [submatrix_apply,diagonal_apply,e.injective.eq_iff]
  rcases x with x | x <;> rcases y with y | y
  · simp only [fromBlocks_apply₁₁,Sum.inl.injEq,Matrix.one_apply]
    split
    · exact x.property
    · rfl
  · simp
  · simp
  simp only [fromBlocks_apply₂₂,Sum.inr.injEq,Matrix.zero_apply]
  split
  · exact (hw x.val).resolve_left x.property
  · rfl

theorem frame_exists {P : Sq D} (hp : P.IsHermitian) (hi : P * P = P) (hn : P ≠ 0) :
    ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
      (f : PathFrame D U Q), f.vᴴ * P * f.v = FloorP U Q := by
  classical
  obtain ⟨V,w,hc,hr,he,hw,i,hx⟩ := spectral_projection hp hi hn
  let e := Equiv.sumCompl (fun i => w i = 1)
  let A := V.submatrix id e
  have ha : Aᴴ * A = 1 := by
    unfold A
    rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,
      hc,submatrix_one e e.injective]
  have hb : A * Aᴴ = 1 := by
    unfold A
    rw [conjTranspose_submatrix,submatrix_mul_equiv,hr,submatrix_id_id]
  refine ⟨{j // w j = 1},{j // ¬ w j = 1},inferInstance,inferInstance,
    inferInstance,inferInstance,⟨⟨i,hx⟩,A,ha,hb⟩,?_⟩
  change Aᴴ * P * A = _
  calc
    _ = Aᴴ * P.submatrix id id * A := rfl
    _ = (Vᴴ * P * V).submatrix e e := by
      unfold A
      rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    _ = _ := by rw [he]; exact slice_diagonal w hw

end NoncommutingTargetRates
