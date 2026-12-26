import QuantumCommon.SupportExtract
import QuantumCommon.TapSlice
import QuantumCommon.TapFixed
import QuantumCommon.TapCorner
import QuantumCommon.PeakFlat
import QuantumCommon.OrbitPhysicalClassical
import QuantumCommon.PairedSupports

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {Y S : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {C R : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

/-- Exact joint self-delivery of two families of positive operators.
The auxiliary supports need only be nonorthogonal. -/
theorem binary_psd_cancel [NeZero d] [NeZero a]
    (hy : ∀ i, (Y i).PosSemidef) (hd : ∀ i, (C i).PosSemidef)
    (hn : C 0 * C 1 ≠ 0)
    (h : ViaMemory k (fun i => Y i ⊗ₖ C i) (fun i => Y i ⊗ₖ C i)) : ViaMemory k Y Y := by
  apply (block_memory_iff (NeZero.pos d) hy).mpr
  intro E he
  by_cases hz : Y 0 * Y 1 * E = 0
  · exact (peak_flat hy he hz).trans (rankExact_one_le ((memory_rank_iff _ _ _).mp h))
  obtain ⟨S,hs⟩ := layer_support_pair Y hy
  obtain ⟨R,hr⟩ := layer_support_pair C hd
  obtain ⟨r,L,hsum,hl,hrank,hcomm,ht⟩ := support_cut hy hd he h
  obtain ⟨J,T,hj,hX,hD⟩ := support_start hy hd hs hr he hz hn hl hcomm ht
  obtain ⟨P,Q,hp,hjp,htq,hm⟩ := nested_minimal hj
  have hx0 := scalarWords.restrict hX hj.1 hp.1 hjp
  have hd0 := scalarWords.restrict hD hj.2.2.2.1 hp.2.2.2.1 htq
  have hall := support_words_scalar hy hd hs hr hp hm hx0 hd0 hl hcomm
  obtain ⟨hP,hp',hep,hQ,hq,hcommP⟩ := hp
  have hh (i) := (hy i).isHermitian
  obtain ⟨u,hu,hpu,hcol⟩ := tap_corner hh he hP hp' hep hall
  obtain ⟨j,v,w,hw,hqw,hj⟩ := tap_hit_fixed hep hq hQ.2 hu hpu hcol hsum hcommP
  have heu : E *ᵥ u = u := by
    calc
      _ = E *ᵥ (P *ᵥ u) := by rw [hpu]
      _ = u := by rw [mulVec_mulVec,hep,hpu]
  apply le_trans (tap_slice (K := L j) (w := w) hh he hu heu
    ⟨fun z => u z.1 * v z.2,hj⟩ ?_) (hrank j)
  intro l
  refine ⟨supportWord Y hy l,supportWord C hd l,supportWord_entire hy l,
    supportWord_entire hd l,supportWord_one hy l,supportWord_joint hy hd (hcomm j) l,?_⟩
  rw [supportWord_zero hd R hr l]
  obtain ⟨b,hb,hb'⟩ := hd0 l
  exact tap_pair_nonzero hQ.1 hw hqw hb hb'

end QuantumCommon
