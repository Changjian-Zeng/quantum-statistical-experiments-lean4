import QuantumCommon.WeightTensor
import QuantumCommon.OrbitPhysicalClassical

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {k l a b m n : ℕ}

/-- Self-delivery also agrees with the branch rank criterion on an empty space. -/
theorem viaMemory_self_rank (k : ℕ) (X : σ → Matrix ι ι ℂ) :
    ViaMemory k X X ↔ RankExact k X X := by
  constructor
  · rintro ⟨r, t, V, D, hs, h⟩
    obtain ⟨Φ, hk, ha⟩ := merge_instrument k r t V D hs
    exact ⟨Φ, hk, fun i => (ha _).trans (h i)⟩
  · intro h
    cases isEmpty_or_nonempty ι with
    | inl he =>
      exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, Fin.elim0, Subsingleton.elim _ _,
        fun i => Subsingleton.elim _ _⟩
    | inr he => exact (memory_rank_iff _ _ _).mpr h

/-- Independent instruments for two registers carrying the same unknown label. -/
theorem viaMemory_product {X : σ → Matrix ι ι ℂ} {Y : σ → Matrix α α ℂ}
    (hx : ViaMemory k X X) (hy : ViaMemory l Y Y) :
    ViaMemory (k*l) (fun i => X i ⊗ₖ Y i) (fun i => X i ⊗ₖ Y i) :=
  (viaMemory_self_rank _ _).mpr
    (rankExact_product ((viaMemory_self_rank _ _).mp hx) ((viaMemory_self_rank _ _).mp hy))

/-- A single reindexing identifies the two blocks with a word of their total length. -/
theorem viaMemory_power_split (X : σ → Matrix ι ι ℂ) (a b : ℕ) :
    ViaMemory k (fun i => tensorPowerMat (X i) (a+b)) (fun i => tensorPowerMat (X i) (a+b)) ↔
    ViaMemory k (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (X i) b)
      (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (X i) b) := by
  let Y := fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (X i) b
  let e := (splitWord ι a b).symm
  have he : (fun i => reindex e e (Y i)) = fun i => tensorPowerMat (X i) (a+b) :=
    funext fun i => (tensor_split (X i) a b).symm
  rw [viaMemory_self_rank, viaMemory_self_rank, ← he]
  exact (rankExact_reindex e Y).symm

/-- Submultiplicativity includes both zero-length cases. -/
theorem viaMemory_power_add {X : σ → Matrix ι ι ℂ}
    (ha : ViaMemory k (fun i => tensorPowerMat (X i) a) (fun i => tensorPowerMat (X i) a))
    (hb : ViaMemory l (fun i => tensorPowerMat (X i) b) (fun i => tensorPowerMat (X i) b)) :
    ViaMemory (k*l) (fun i => tensorPowerMat (X i) (a+b))
      (fun i => tensorPowerMat (X i) (a+b)) :=
  (viaMemory_power_split X a b).mpr (viaMemory_product ha hb)

end QuantumCommon
