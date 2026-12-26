import QuantumCommon.PolarTensor

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Nonempty α] {k m n : ℕ}

variable (hc : ∀ {d a : ℕ} [NeZero d] [NeZero a]
    {Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ},
    (∀ i, (Y i).PosSemidef) → (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
    ViaMemory k (fun i => Y i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i) → ViaMemory k Y Y)

include hc

/-- Transfer a binary cancellation law from ordinal coordinates to arbitrary
finite nonempty spaces without changing the instrument bound. -/
theorem viaMemory_cancel_reindex {X : Fin 2 → Matrix ι ι ℂ} {B : Fin 2 → Matrix α α ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hb : ∀ i, (B i).PosSemidef) (hn : B 0 * B 1 ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ B i) (fun i => X i ⊗ₖ B i)) : ViaMemory k X X := by
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin α
  let Y := fun i => reindex e e (X i)
  let D := fun i => reindex f f (B i)
  have hy (i) : (Y i).PosSemidef := (hx i).submatrix e.symm
  have hd (i) : (D i).PosSemidef := (hb i).submatrix f.symm
  have hne : D 0 * D 1 ≠ 0 := by
    intro hz
    change (B 0).submatrix f.symm f.symm * (B 1).submatrix f.symm f.symm = 0 at hz
    rw [submatrix_mul_equiv] at hz
    apply hn
    ext i j
    simpa using congrArg (fun A => A (f i) (f j)) hz
  rw [memory_rank_iff, rankExact_reindex (e.prodCongr f)] at h
  rw [memory_rank_iff, rankExact_reindex e]
  exact (memory_rank_iff _ _ _).mp (hc hy hd hne ((memory_rank_iff _ _ _).mpr h))

/-- Monotonicity in the number of copies follows from binary cancellation.
Orthogonal pairs use the commuting criterion and need no cancellation. -/
theorem viaMemory_power_mono {X : Fin 2 → Matrix ι ι ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hmn : m ≤ n)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n)) :
    ViaMemory k (fun i => tensorPowerMat (X i) m) (fun i => tensorPowerMat (X i) m) := by
  by_cases hz : X 0 * X 1 = 0
  · have hr : X 1 * X 0 = 0 := by
      simpa only [conjTranspose_mul, (hx 0).isHermitian.eq, (hx 1).isHermitian.eq,
        conjTranspose_zero] using congrArg Matrix.conjTranspose hz
    have he := commuting_power_memory_iff (n := m) (k := k) X (fun i => (hx i).isHermitian)
      (hz.trans hr.symm)
    exact he.mpr (rankExact_one_le ((memory_rank_iff _ _ _).mp h))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hn : tensorPowerMat (X 0) r * tensorPowerMat (X 1) r ≠ 0 := by
    rw [tensorPowerMat_mul]
    obtain ⟨i, j, hij⟩ : ∃ i j, (X 0 * X 1) i j ≠ 0 := by
      by_contra! he
      exact hz (Matrix.ext he)
    intro he
    have hh := congrArg (fun A => A (fun _ => i) (fun _ => j)) he
    simp [tensorPowerMat_apply, hij] at hh
  exact viaMemory_cancel_reindex hc (fun i => tensorPowerMat_posSemidef (hx i) m)
    (fun i => tensorPowerMat_posSemidef (hx i) r) hn ((viaMemory_power_split X m r).mp h)

end QuantumCommon
