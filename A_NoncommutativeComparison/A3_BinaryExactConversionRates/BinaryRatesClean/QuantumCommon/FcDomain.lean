import QuantumCommon.FcRows

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

def fcChannels (I G : Type) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :
    Set (Sq (I × G)) := {C | C.PosSemidef ∧
    ∀ a b : I, (∑ j : G, C (a,j) (b,j)) = if a=b then 1 else 0}

theorem fcFits_choi (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (p : Fin 2 → ℝ) :
    FcFits X Y p ↔ ∃ C : fcChannels I G, ∀ i,
        ((p i : ℂ) • linearOfChoi C.val (X i)) ≤ Y i := by
  constructor
  · rintro ⟨Φ,h⟩
    have hm : choiOnPairs Φ.toLinearMap ∈ fcChannels I G := by
      refine ⟨channel_choi_psd _ (kraus_channel Φ),(choi_trace_iff _).mp ?_⟩
      rw [linearOfChoi_of_choi]
      exact Φ.apply_trace
    refine ⟨⟨_,hm⟩,fun i => ?_⟩
    simp only [linearOfChoi_of_choi]
    exact (loewnerLE_iff_le _ _).mp (h i)
  · rintro ⟨⟨C,hp,ht⟩,h⟩
    obtain ⟨Ψ,_,he⟩ := kraus_of_choi_psd (linearOfChoi C) ((choi_trace_iff _).mpr ht)
      (by rwa [choi_of_linearOfChoi])
    refine ⟨Ψ,fun i => ?_⟩
    rw [he]
    exact (loewnerLE_iff_le _ _).mpr (h i)

theorem fcFits_closed (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :
    IsClosed {p | FcFits X Y p} := by
  let D := fcChannels I G
  have : CompactSpace D := isCompact_iff_compactSpace.mp winSDP_compact
  let S := {a : (Fin 2 → ℝ) × D | ∀ i,
    ((a.1 i : ℂ) • linearOfChoi a.2.val (X i)) ≤ Y i}
  have he : {p | FcFits X Y p} = Prod.fst '' S := by
    ext p
    rw [mem_ofPred,fcFits_choi]
    exact ⟨fun ⟨C,h⟩ => ⟨(p,C),h,rfl⟩,fun ⟨⟨_,C⟩,h,rfl⟩ => ⟨C,h⟩⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  unfold S
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have hc : Continuous (fun C : Sq (I × G) => linearOfChoi C (X i)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun C : Sq (I × G) => ∑ z, ∑ w, X i z w * C (z,a) (w,b))
    fun_prop
  have hv : Continuous (fun a : (Fin 2 → ℝ) × D => (a.1 i : ℂ)) := by fun_prop
  exact isClosed_le (Continuous.smul hv
    (hc.comp (continuous_subtype_val.comp continuous_snd))) continuous_const

end QuantumCommon
