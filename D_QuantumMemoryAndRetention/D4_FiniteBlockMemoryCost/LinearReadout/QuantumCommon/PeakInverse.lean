import QuantumCommon.PairedShort
import QuantumCommon.CyclicEmbed

/-! Threshold invariance under simultaneous inversion and a common isometry. -/
noncomputable section
namespace QuantumCommon

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {σ : Type} {k d r : ℕ}

private theorem peak_commute_reverse {A X Y : Matrix (Fin d) (Fin d) ℂ}
    (hxy : X * Y = 1) (hyx : Y * X = 1) (h : A * X = X * A) :
    A * Y = Y * A := by
  calc
    _ = Y * (X * A) * Y := by rw [← Matrix.mul_assoc Y, hyx, Matrix.one_mul]
    _ = _ := by rw [← h, Matrix.mul_assoc Y, Matrix.mul_assoc A, hxy, Matrix.mul_one]

/-- The commutant is unchanged by inverting every positive definite row. -/
theorem peak_inverse_commutant {X : σ → Matrix (Fin d) (Fin d) ℂ}
    (hx : ∀ i, (X i).PosDef) : rowComm (fun i => (X i)⁻¹) = rowComm X := by
  have hu (i) := (Matrix.isUnit_iff_isUnit_det _).mp (hx i).isUnit
  have hv (i) := Matrix.nonsing_inv_mul _ (hu i)
  have hw (i) := Matrix.mul_nonsing_inv _ (hu i)
  ext A
  exact ⟨fun h i => peak_commute_reverse (hv i) (hw i) (h i),
    fun h i => peak_commute_reverse (hw i) (hv i) (h i)⟩

theorem memory_inverse_iff [NeZero d] {X : σ → Matrix (Fin d) (Fin d) ℂ}
    (hx : ∀ i, (X i).PosDef) :
    ViaMemory k (fun i => (X i)⁻¹) (fun i => (X i)⁻¹) ↔ ViaMemory k X X := by
  have hn := NeZero.pos d
  rw [block_memory_iff hn (fun i => (hx i).inv.posSemidef),
    block_memory_iff hn (fun i => (hx i).posSemidef)]
  unfold blockBound
  rw [peak_inverse_commutant hx]

section
variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype τ] [DecidableEq τ] [Nonempty τ]

theorem memory_isometry_iff (X : σ → Matrix ι ι ℂ)
    (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1) :
    ViaMemory k (fun i => V * X i * Vᴴ) (fun i => V * X i * Vᴴ) ↔ ViaMemory k X X := by
  rw [memory_rank_iff, memory_rank_iff, rankExact_isometry_iff X V hv]

theorem memory_isometry_aux_iff [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (X : σ → Matrix ι ι ℂ) (D : σ → Matrix κ κ ℂ) (V : Matrix τ ι ℂ)
    (hv : Vᴴ * V = 1) :
    ViaMemory k (fun i => (V * X i * Vᴴ) ⊗ₖ D i) (fun i => (V * X i * Vᴴ) ⊗ₖ D i) ↔
      ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  rw [memory_rank_iff, memory_rank_iff, rankExact_isometry_aux_iff X D V hv]

end

/-- Inversion takes place on the chosen nonempty support. The initial rows
can be singular and the solutions may be chosen separately for each row. -/
theorem memory_shorted_iff [NeZero d] [NeZero r]
    {Y T : σ → Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin r) ℂ}
    {F : σ → Matrix (Fin d) (Fin r) ℂ} (hy : ∀ i, (Y i).PosSemidef)
    (hv : Vᴴ * V = 1) (hf : ∀ i, Y i * F i = V) (ht : ∀ i, isLayerShort (Y i) V (T i)) :
    ViaMemory k T T ↔ ViaMemory k (fun i => Vᴴ * F i) (fun i => Vᴴ * F i) := by
  have he : T = fun i => V * (Vᴴ * F i)⁻¹ * Vᴴ :=
    funext fun i => short_identify (hy i) hv (hf i) (ht i)
  rw [he, memory_isometry_iff (fun i => (Vᴴ * F i)⁻¹) V hv]
  exact memory_inverse_iff (fun i => short_gram_pd (hy i) hv (hf i))

end QuantumCommon
