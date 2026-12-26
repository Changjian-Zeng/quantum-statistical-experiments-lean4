import QuantumCommon.Measurement
import QuantumCommon.Memory

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype ο] [DecidableEq ο]

/-- Joint criterion for all the probabilities of a finite classical target.
One PSD matrix per outcome, with a single Gram constraint on their sum. -/
theorem classical_gram_iff [Nonempty ο] (A : Matrix ι α ℂ) (T : τ → Matrix α α ℂ)
    (y : τ → ο → ℂ) :
    Exact (fun i => A * T i * Aᴴ) (fun i => diagonal (y i)) ↔
      ∃ D : ο → Matrix α α ℂ, (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = Aᴴ * A ∧
        ∀ i j, (D j * T i).trace = y i j := by
  constructor
  · rintro ⟨Φ,h⟩
    obtain ⟨E,he,hs,hr⟩ := QuantumErasure.effects_of_channel Φ
    refine ⟨fun j => Aᴴ * E j * A,fun j => (he j).conjTranspose_mul_mul_same A,?_,?_⟩
    · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one]
    · intro i j
      have u := hr (A * T i * Aᴴ) j
      rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, h i] at u
      exact u.trans (diagonal_apply_eq _ _)
  · rintro ⟨D,hd,hs,hr⟩
    obtain ⟨Φ,h⟩ := multi_readout A D hd hs
    exact ⟨Φ, fun i => by rw [h, funext (hr i)]⟩

/-- In preparation coordinates only the diagonal block traces are prescribed,
but the reconstructed Gram matrix includes every pair of different labels. -/
theorem classical_blocks_iff [Nonempty ο] [Fintype τ] {δ : τ → Type}
    [∀ i, Fintype (δ i)] [DecidableEq (Σ i, δ i)]
    (A : (i : τ) → Matrix ι (δ i) ℂ) (y : τ → ο → ℂ) :
    Exact (fun i => A i * (A i)ᴴ) (fun i => diagonal (y i)) ↔
      ∃ D : ο → Matrix (Σ i, δ i) (Σ i, δ i) ℂ,
        (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = (assemble A)ᴴ * assemble A ∧
        ∀ i j, ((D j).submatrix (Sigma.mk i) (Sigma.mk i)).trace = y i j := by
  have block (M : Matrix (Σ i, δ i) (Σ i, δ i) ℂ) (i : τ) :
      (M * mask (δ := δ) i).trace = (M.submatrix (Sigma.mk i) (Sigma.mk i)).trace := by
    rw [mask, ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, times_insert]
    have l : (insertCol (δ := δ) i)ᴴ * columns M i =
        M.submatrix (Sigma.mk i) (Sigma.mk i) := by
      have e := times_insert (columns M i)ᴴ i
      have g := congrArg Matrix.conjTranspose e
      rw [conjTranspose_mul, conjTranspose_conjTranspose] at g
      rw [g]
      ext x y
      simp [columns]
    rw [l]
  simpa only [restrict_assemble, block] using
    classical_gram_iff (assemble A) (mask (δ := δ)) y

private def discardOffDiagonal (ο : Type) [Fintype ο] [DecidableEq ο] : CPTPMap ο ο where
  krausLen := Fintype.card ο
  kraus := fun r =>
    let j := (Fintype.equivFin ο).symm r
    single j j (1:ℂ)
  trace_preserving := by
    rw [← (Fintype.equivFin ο).sum_comp]
    simp [Matrix.sum_single_one]

private theorem keep_diagonal (x : ο → ℂ) :
    (discardOffDiagonal ο).apply (diagonal x) = diagonal x := by
  change ∑ r : Fin (Fintype.card ο), _ = _
  rw [← (Fintype.equivFin ο).sum_comp]
  simp only [discardOffDiagonal, Equiv.symm_apply_apply, conjTranspose_single, star_one]
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply,
    Matrix.diagonal_apply, ite_and]

/-- Free classical labels suffice for any fixed attainable classical experiment. -/
theorem classical_memory_one [Nonempty ο] (X : τ → Matrix ι ι ℂ) (y : τ → ο → ℂ) :
    ViaMemory 1 X (fun i => diagonal (y i)) ↔ Exact X (fun i => diagonal (y i)) := by
  rw [memory_rank_iff]
  constructor
  · rintro ⟨Φ,_,h⟩
    exact ⟨Φ,h⟩
  · rintro ⟨Φ,h⟩
    refine ⟨(discardOffDiagonal ο).comp Φ, ?_, fun i => ?_⟩
    · intro t
      refine (rank_mul_le_left _ _).trans ?_
      have u (j : ο) : (single j j (1:ℂ)).rank ≤ 1 := by
        have he : single j j (1:ℂ) = single j () (1:ℂ) * single () j (1:ℂ) := by simp
        rw [he]
        exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (single j () (1:ℂ)))
      exact u _
    · rw [CPTPMap.comp_apply, h i, keep_diagonal]

end QuantumCommon
