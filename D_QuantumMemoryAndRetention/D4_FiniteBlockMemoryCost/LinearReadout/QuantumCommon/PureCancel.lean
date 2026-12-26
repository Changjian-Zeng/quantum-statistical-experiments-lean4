import QuantumCommon.AnchorExact
import QuantumCommon.PureCorner

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- Even for singular system operators, no pairwise nonorthogonal
family of pure auxiliary states can reduce exact memory. -/
theorem pure_auxiliary_cancel [NeZero d] [NeZero a]
    {v : σ → Fin a → ℂ} (hx : ∀ i, (X i).PosSemidef)
    (hu : ∀ i, star (v i) ⬝ᵥ v i = 1) (hn : ∀ i j, star (v i) ⬝ᵥ v j ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ vecProj (v i)) (fun i => X i ⊗ₖ vecProj (v i))) :
    ViaMemory k X X := by
  apply (block_memory_iff (NeZero.pos d) hx).mpr
  intro E he
  by_cases hz : ∀ i, X i * E = 0
  · exact (dormant_block he hz).trans (rankExact_one_le ((memory_rank_iff _ _ _).mp h))
  obtain ⟨i,hi⟩ := not_forall.mp hz
  obtain ⟨_,L,hsum,hl,hrank,hcomm,ht⟩ := support_cut hx (pure_proj_psd v) he h
  obtain ⟨_,hj⟩ := pure_corner hx hu he i hi hl hcomm ht
  exact anchor_lower hx (pure_proj_psd v) (pure_layer hu) he hsum hl hrank hcomm hj
    (pure_scalar_words hn i)

end QuantumCommon
