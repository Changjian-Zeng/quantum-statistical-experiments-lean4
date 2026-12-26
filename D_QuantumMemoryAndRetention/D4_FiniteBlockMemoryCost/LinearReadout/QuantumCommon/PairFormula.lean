import QuantumCommon.PairOpt

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {h l : ℕ} [NeZero h]
    {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Nonempty α]

/-- This criterion involves only the irreducible summands of the
binary subfamilies of the original system. -/
theorem optionalFamily_blocks [NeZero d] {Y : Fin h → Matrix (Fin d) (Fin d) ℂ}
    (hy : ∀ i, (Y i).PosSemidef) :
    optionalFamily k Y ↔ ∀ f : Fin 2 → Fin h, blockBound k (fun i => Y (f i)) := by
  rw [optionalFamily_iff hy]
  exact forall_congr' fun f => block_memory_iff (NeZero.pos d) (fun t => hy (f t))

theorem optionalFamily_product {Y : Fin h → Matrix ι ι ℂ} {Z : Fin h → Matrix α α ℂ}
    (hy : ∀ i, (Y i).PosSemidef) (hz : ∀ i, (Z i).PosSemidef)
    (ha : optionalFamily k Y) (hb : optionalFamily l Z) :
    optionalFamily (k*l) (fun i => Y i ⊗ₖ Z i) := by
  apply (optionalFamily_iff (fun i => (hy i).kronecker (hz i))).mpr
  exact fun f => viaMemory_product (ha.restrict hy f) (hb.restrict hz f)

theorem optionalFamily_power_add {Y : Fin h → Matrix ι ι ℂ} {m n : ℕ}
    (hy : ∀ i, (Y i).PosSemidef)
    (ha : optionalFamily k (fun i => tensorPowerMat (Y i) m))
    (hb : optionalFamily l (fun i => tensorPowerMat (Y i) n)) :
    optionalFamily (k*l) (fun i => tensorPowerMat (Y i) (m+n)) := by
  apply (optionalFamily_iff (fun i => tensorPowerMat_posSemidef (hy i) (m+n))).mpr
  exact fun f => viaMemory_power_add (X := fun i => Y (f i))
    (ha.restrict (fun i => tensorPowerMat_posSemidef (hy i) m) f)
    (hb.restrict (fun i => tensorPowerMat_posSemidef (hy i) n) f)

end QuantumCommon
