import QuantumCommon.ArcWitness
import QuantumCommon.TapCorner
import QuantumCommon.TapHit
import QuantumCommon.TapRank

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

theorem arc_block_lower [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosDef)
    (he : IsMinProjIn (rowComm X) E)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) : E.rank ≤ k := by
  obtain ⟨r,L,hs,hl,hr,hc,ht⟩ := arc_cut hx hd he h
  obtain ⟨P,Q,hp,hm⟩ := arc_minimal he.1.2 he.2.1 ht
  have hall := arc_words_scalar hx hd hp hm hl hc
  obtain ⟨hP,hn,hep,_,hq,hcomm⟩ := hp
  have hh (i) := (hx i).isHermitian
  obtain ⟨u,hu,hpu,hcol⟩ := tap_corner hh he hP hn hep hall
  obtain ⟨j,v,w,hw,hj⟩ := tap_hit hep hq hu hpu hcol hs hcomm
  have heu : E *ᵥ u = u := by
    calc
      _ = E *ᵥ (P *ᵥ u) := by rw [hpu]
      _ = u := by rw [mulVec_mulVec,hep,hpu]
  exact (tap_rank hh hd he hu heu hw (hc j) hj).trans (hr j)

/-- Positive definite auxiliary rows cannot reduce the quantum register.
Labels may be infinite. No trace condition or simple spectrum is needed. -/
theorem faithful_memory_cancel [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosDef)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ViaMemory k X X :=
  (block_memory_iff (NeZero.pos d) (fun i => (hx i).posSemidef)).mpr
    (fun _ he => arc_block_lower hx hd he h)

theorem binary_memory_cancel [NeZero d] {Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    (hy : ∀ i, (Y i).PosDef) (ht : ∀ i, (Y i).trace = 1)
    (C : QuantumCat.Experiment 2 a) (hc : QuantumCat.IsPairwiseNonOrthogonal C)
    (h : ViaMemory k (fun i => Y i ⊗ₖ C i) (fun i => Y i ⊗ₖ C i)) : ViaMemory k Y Y := by
  let _ : NeZero a := ⟨hc.1.ne'⟩
  obtain ⟨m,hm,_,B,hB,h',_⟩ := orbit_rank_compression Y hy ht C hc
    ((memory_rank_iff _ _ _).mp h)
  let _ : NeZero m := ⟨hm.ne'⟩
  exact faithful_memory_cancel hy (fun i => (hB i).1) ((memory_rank_iff _ _ _).mpr h')

end QuantumCommon
