import QuantumCommon.CornerFinite
import QuantumCommon.CornerLabels
import QuantumCommon.OrbitSpanCat

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open CatalystCenterPetz
variable {N k : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {E A B : Matrix (Fin N) (Fin N) ℂ}

/-- All input labels are tested by a single instrument. -/
theorem block_rank_iff (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef) :
    RankExact k X X ↔ blockBound k X := by
  obtain ⟨s,he,hc⟩ := corner_finite_labels X
  rw [← hc k,finite_block_iff hn (X := fun i : ↥s => X i.val) (fun i => hx i.val)]
  unfold blockBound
  rw [he]

theorem block_memory_iff (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef) :
    ViaMemory k X X ↔ blockBound k X := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  rw [memory_rank_iff,block_rank_iff hn hx]

theorem memory_resolution_iff (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef) :
    ViaMemory k X X ↔ smallResolution k X := by
  rw [block_memory_iff hn hx]
  have hh (i) := (hx i).isHermitian
  exact ⟨minimal_resolution hn hh,fun h _ he => resolution_bounds_minimal hh h he⟩

def blockWidth (S : StarSubalgSkeleton (rowComm X)) :=
  Finset.univ.sup fun j => (S.p j).rank

theorem memory_width_iff (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef)
    (S : StarSubalgSkeleton (rowComm X)) :
    ViaMemory k X X ↔ blockWidth S ≤ k := by
  unfold blockWidth
  rw [Finset.sup_le_iff]
  constructor
  · intro h j _
    exact (block_memory_iff hn hx).mp h _ (S.p_min j)
  · intro h
    exact (memory_resolution_iff hn hx).mpr ⟨S.m,S.p,fun j => (S.p_min j).1.1,
      fun j => h j (Finset.mem_univ j),S.p_sum⟩

theorem block_width_unique (hn : 0 < N) (hx : ∀ i, (X i).PosSemidef)
    (S T : StarSubalgSkeleton (rowComm X)) : blockWidth S = blockWidth T := by
  exact le_antisymm ((memory_width_iff hn hx S).mp ((memory_width_iff hn hx T).mpr le_rfl))
    ((memory_width_iff hn hx T).mp ((memory_width_iff hn hx S).mpr le_rfl))

/-- A single finite subfamily preserves the threshold at all dimensions. -/
theorem memory_finite_labels (hn : 0 < N) (X : σ → Matrix (Fin N) (Fin N) ℂ) :
    ∃ s : Finset σ, s.card ≤ N ^ 2 ∧ ∀ k,
      ViaMemory k (fun i : ↥s => X i.val) (fun i : ↥s => X i.val) ↔ ViaMemory k X X := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨s,hs,_,he⟩ := corner_finite_labels_bound X
  exact ⟨s,hs,fun k => by rw [memory_rank_iff,memory_rank_iff,he]⟩

/-- General finite register, with its original index type. -/
theorem exact_memory_width {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : σ → Matrix ι ι ℂ) (hy : ∀ i, (Y i).PosSemidef) :
    ∃ S : StarSubalgSkeleton (rowComm (fun i =>
      reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (Y i))),
      ∀ k, ViaMemory k Y Y ↔ blockWidth S ≤ k := by
  let e := Fintype.equivFin ι
  let Z := fun i => reindex e e (Y i)
  have hz (i) : (Z i).PosSemidef := (hy i).submatrix e.symm
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  let _ : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,hn⟩⟩
  obtain ⟨S⟩ := exists_starSubalgSkeleton hn (rowComm_subalg (fun i => (hz i).isHermitian))
  refine ⟨S,fun k => ?_⟩
  rw [memory_rank_iff,rankExact_reindex e,← memory_rank_iff]
  exact memory_width_iff hn hz S

end QuantumCommon
