import QuantumCommon.PolarMono
import QuantumCommon.WeightExact

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k : ℕ}

variable (hc : ∀ {d a : ℕ} [NeZero d] [NeZero a]
    {Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ},
    (∀ i, (Y i).PosSemidef) → (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
    ViaMemory k (fun i => Y i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i) → ViaMemory k Y Y)

include hc

/-- Binary cancellation identifies optional delivery with the original
memory criterion on arbitrary nonempty finite spaces. -/
theorem optional_iff_viaMemory {X : Fin 2 → Matrix ι ι ℂ}
    (hx : ∀ i, (X i).PosSemidef) : optionalDelivery k X ↔ ViaMemory k X X := by
  constructor
  · rintro ⟨d, D, hd, h⟩
    let _ : Nonempty (Fin d) := ⟨⟨0, hd.1⟩⟩
    have hp (i) := (zero_psd_iff _).mp (hd.2.1 i).1
    have hn : D 0 * D 1 ≠ 0 := by
      intro hzero
      have ht := hd.2.2 0 1
      rw [hzero, trace_zero, Complex.zero_re] at ht
      exact lt_irrefl _ ht
    exact viaMemory_cancel_reindex hc hx hp hn h
  · exact fun h => optional_ordinary ((memory_rank_iff _ _ _).mp h)

end QuantumCommon
