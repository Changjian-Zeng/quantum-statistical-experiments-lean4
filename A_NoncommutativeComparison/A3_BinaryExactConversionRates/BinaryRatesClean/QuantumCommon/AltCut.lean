import QuantumCommon.AltCritical
import QuantumCommon.AltExtend
import QuantumCommon.AltHellyExact

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


open Set Filter Topology

variable {u : WinFace X} {v : WinFace Y} {C : Sq (u.W × v.W)} {T : Finset ℚ} {p : ℝ}

def altCut (u : WinFace X) (v : WinFace Y) (T : Finset ℚ) :=
  sInf {c : ℝ | 1 ≤ c ∧ ∃ C, WinSDP u v c T C}

theorem altGrid_from (hT : ∀ q ∈ T, WinLabel q) {Ψ : CPTPMap u.W v.W}
    (h : WinMeets u v Ψ c) : WinSDP u v c T (choiOnPairs Ψ.toLinearMap) := by
  refine winSDP_iff.mpr ⟨Ψ,rfl,h.1,fun q hq => ?_⟩
  obtain ⟨hl,hu,hn⟩ := hT q hq
  exact h.2.2 q hl.le hu.le hn

theorem altGrid_raise (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hp : c ≤ p) (hT : ∀ q ∈ T, WinLabel q) (h : WinSDP u v c T C) :
    WinSDP u v p T C := by
  rcases hp.eq_or_lt with rfl|hlt
  · exact h
  have hd : C ∈ altDomain u v := ⟨h.1,h.2.1,h.2.2.1,by simp⟩
  refine ⟨h.1,h.2.1,h.2.2.1,fun q hq => ?_⟩
  obtain ⟨hl,hu,hn⟩ := hT q hq
  let s : AltInterval := ⟨q,hl.le,hu.le⟩
  have he : AltPart u v c {s} 0 C := by
    refine ⟨hd,fun z hz => ?_⟩
    rw [Finset.mem_singleton.mp hz,zero_smul,sub_zero]
    change (altPath u v c q C).PosSemidef
    rw [altPath_rat hx hy hc hd hn]
    exact h.2.2.2 q hq
  obtain ⟨a,ha,hh⟩ := altPart_stronger hc hlt he
  have hs := (hh.2 s (Finset.mem_singleton_self _)).add (PosSemidef.one.smul ha.le)
  rw [sub_add_cancel] at hs
  change (altPath u v p q C).PosSemidef at hs
  rw [altPath_rat hx hy (hc.trans hlt) hd hn] at hs
  exact hs

theorem altCut_spec (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hT : ∀ q ∈ T, WinLabel q) :
    1 ≤ altCut u v T ∧ ∃ C, ∀ c : ℝ, 1 ≤ c →
      (WinSDP u v c T C ↔ altCut u v T ≤ c) ∧
      ((∃ D, WinSDP u v c T D) ↔ altCut u v T ≤ c) := by
  let S := {c : ℝ | 1 ≤ c ∧ ∃ D, WinSDP u v c T D}
  have hs : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro d hd
    rcases lt_or_ge d 1 with hn|hn
    · filter_upwards [gt_mem_nhds hn] with z hz
      exact fun he => hz.not_ge he.1
    have hh := (altFails_iff (hx 0).1 (hy 0).1 u v d T).mpr fun D h => hd ⟨hn,D,h⟩
    filter_upwards [altFails_nearby u v (zero_lt_one.trans_le hn) hh] with z hz
    rintro ⟨_,D,hD⟩
    exact (altFails_iff (hx 0).1 (hy 0).1 u v z T).mp hz D hD
  obtain ⟨p,hp,Ψ,hΨ⟩ := altScale_some hx hy u v
  have hne : S.Nonempty := ⟨p,hp,_,altGrid_from hT hΨ⟩
  have hm : IsLeast S (altCut u v T) := hs.isLeast_csInf hne ⟨1, fun _ h => h.1⟩
  obtain ⟨hl,C,hC⟩ := hm.1
  refine ⟨hl,C,fun d hd => ?_⟩
  have h₁ := fun h => altGrid_raise (hx 0).1 (hy 0).1 (zero_lt_one.trans_le hl)
    (show altCut u v T ≤ d from h) hT hC
  exact ⟨⟨fun h => hm.2 ⟨hd,C,h⟩,h₁⟩,⟨fun h => hm.2 ⟨hd,h⟩,fun h => ⟨C,h₁ h⟩⟩⟩

end QuantumCommon
