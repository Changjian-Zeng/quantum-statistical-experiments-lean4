import BlockDiagMemory.Basic

/-!
# Classical readout of a finite quantum channel

The forward construction uses the *same* effects on every input. The converse
constructs a single Kraus channel whose action is diagonal on all matrices.
Neither construction needs full rank, normalized inputs, or a nonempty index type.
-/

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pull the coordinate projections back through the adjoint channel. -/
theorem effects_of_channel (Φ : CPTPMap ι κ) :
    ∃ E : κ → Matrix ι ι ℂ, (∀ k, (E k).PosSemidef) ∧ (∑ k, E k) = 1 ∧
      ∀ (X : Matrix ι ι ℂ) (k : κ), (E k * X).trace = Φ.apply X k k := by
  let E := fun k : κ => ∑ r, (Φ.kraus r)ᴴ * single k k (1 : ℂ) * Φ.kraus r
  refine ⟨E, ?_, ?_, ?_⟩
  · intro k
    have hk : (single k k (1 : ℂ)).PosSemidef := by
      simpa using posSemidef_conjTranspose_mul_self (single k k (1 : ℂ))
    exact Matrix.posSemidef_sum _ fun r _ => hk.conjTranspose_mul_mul_same (Φ.kraus r)
  · unfold E
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]
    exact Φ.trace_preserving
  · intro X k
    simp only [E, Matrix.sum_mul, Matrix.trace_sum, CPTPMap.apply, CPMap.apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_assoc (Φ.kraus r)ᴴ, Matrix.mul_assoc (Φ.kraus r)ᴴ,
      Matrix.trace_mul_comm, Matrix.mul_assoc (single k k (1 : ℂ)),
      Matrix.mul_assoc (single k k (1 : ℂ)), Matrix.trace_single_mul, one_smul]

/-- A single Kraus family realizes a POVM, including vanishing off-diagonal entries. -/
theorem channel_of_effects (E : κ → Matrix ι ι ℂ)
    (hp : ∀ k, (E k).PosSemidef) (hs : (∑ k, E k) = 1) :
    ∃ Φ : CPTPMap ι κ, ∀ X : Matrix ι ι ℂ,
      Φ.apply X = diagonal (fun k => (E k * X).trace) := by
  let V := fun k => CFC.sqrt (E k)
  have hV : ∀ k, (V k)ᴴ * V k = E k := by
    intro k
    have h : (V k).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [h.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hp k).nonneg
  let K := fun p : κ × ι => single p.1 p.2 (1 : ℂ) * V p.1
  let e := Fintype.equivFin (κ × ι)
  have hsum : ∑ r, (K (e.symm r))ᴴ * K (e.symm r) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, K, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_single, star_one]
    have aux (k : κ) (i : ι) :
        (V k)ᴴ * single i k (1 : ℂ) * (single k i (1 : ℂ) * V k) =
          (V k)ᴴ * single i i (1 : ℂ) * V k := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (V k)ᴴ, single_mul_single_same, one_mul]
    simp only [aux, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one,
      Matrix.mul_one, hV, hs]
  refine ⟨{ krausLen := Fintype.card (κ × ι), kraus := fun r => K (e.symm r),
            trace_preserving := hsum }, ?_⟩
  intro X
  change ∑ r, K (e.symm r) * X * (K (e.symm r))ᴴ = _
  rw [← e.sum_comp, ← Matrix.sum_single_eq_diagonal]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, K, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_single, star_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  have aux (i : ι) :
      single k i (1 : ℂ) * V k * X * ((V k)ᴴ * single i k (1 : ℂ)) =
        single k k ((V k * X * (V k)ᴴ) i i) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (single k i (1 : ℂ)),
      Matrix.mul_assoc (single k i (1 : ℂ)), single_mul_mul_single, one_mul, mul_one]
  simp only [aux]
  rw [← hV k, ← Matrix.trace_mul_cycle (V k) X (V k)ᴴ]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, Matrix.diag_apply]
  split <;> simp_all only [Finset.sum_const_zero]

/-- Simultaneous production of the two diagonal outputs is equivalent to reading
the two prescribed trace vectors using one measurement. -/
theorem readout_iff (X Y : Matrix ι ι ℂ) (x y : Fin 3 → ℂ) :
    (∃ Φ : CPTPMap ι (Fin 3), Φ.apply X = Matrix.diagonal x ∧ Φ.apply Y = Matrix.diagonal y) ↔
    ∃ E : Fin 3 → Matrix ι ι ℂ, (∀ k, (E k).PosSemidef) ∧ (∑ k, E k) = 1 ∧
      (∀ k, (E k * X).trace = x k) ∧ (∀ k, (E k * Y).trace = y k) := by
  constructor
  · rintro ⟨Φ, hx, hy⟩
    obtain ⟨E, hp, hs, h⟩ := effects_of_channel Φ
    exact ⟨E, hp, hs, fun k => by rw [h X k, hx, diagonal_apply_eq],
      fun k => by rw [h Y k, hy, diagonal_apply_eq]⟩
  · rintro ⟨E, hp, hs, hx, hy⟩
    obtain ⟨Φ, h⟩ := channel_of_effects E hp hs
    exact ⟨Φ, by rw [h X, funext hx], by rw [h Y, funext hy]⟩

end QuantumErasure
