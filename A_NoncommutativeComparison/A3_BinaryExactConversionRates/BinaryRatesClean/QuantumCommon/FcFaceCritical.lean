import QuantumCommon.FcFaceCurve
import QuantumCommon.FcSigned

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {c : ℝ}

/-- A single positive parameter in the interior suffices to exclude a
    zero lower endpoint for the full family of real tests. -/
theorem fcFace_lower (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 0 < c)
    {C : Sq (u.W × v.W)} (h : AltLevel u v c 0 C) :
    altMinimum u / altMaximum v ≤ c := by
  have hh := altGrid_restrict hx hy hc (le_refl 2) h
  refine ConsumerAlt.requiredScale hx hy u v (T := winNetNat 2)
    ⟨_,altPhase_half_mem⟩ (winNetNat_good (le_refl 2)) hc (C := C) ?_
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,fun a ha => by
    simpa only [zero_smul,sub_zero,altMatrix] using hh.2 a ha⟩

/-- The continuous optimum crosses zero at a positive scale. No
    truncation at one is imposed. -/
theorem fcFace_root (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ a : ℝ, 0 < a ∧ altMinimum u / altMaximum v ≤ a ∧
      a ≤ altMaximum u / altMinimum v ∧ altMaxFloor u v a = 0 := by
  let l := altMinimum u / altMaximum v
  let r := altMaximum u / altMinimum v
  have hl : 0 < l := div_pos (altMinimum_pos u) (altMaximum_pos v)
  have hr : 0 < r := div_pos (altMaximum_pos u) (altMinimum_pos v)
  have hn := altDomain_nonempty hx hy u v
  obtain ⟨D,hD⟩ := altDomain_nonempty hx hy u v
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hD
  have hu : AltLevel u v r 0 (choiOnPairs Ψ.toLinearMap) := by
    refine ⟨hD,fun s => ?_⟩
    simpa only [r,altLine,div_mul_cancel₀ _ (altMinimum_pos v).ne',sub_self,zero_smul]
      using altScale_gap u v Ψ hr s.val
  have hlr : l ≤ r := fcFace_lower (hx 0).1 (hy 0).1 u v hr hu
  have hu' := (altMaxFloor_best u v hn hr 0).mp ⟨_,hu⟩
  have hl' : altMaxFloor u v (l/2) < 0 := by
    by_contra! h
    obtain ⟨C,hC⟩ := (altMaxFloor_best u v hn (half_pos hl) 0).mpr h
    exact (half_lt_self hl).not_ge (fcFace_lower (hx 0).1 (hy 0).1 u v (half_pos hl) hC)
  have hh := (altMaxFloor_continuousOn u v).mono
    (show Set.Icc (l/2) r ⊆ Set.Ioi (0:ℝ) from fun _ h => (half_pos hl).trans_le h.1)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ((half_lt_self hl).le.trans hlr) hh
    (show 0 ∈ Set.Icc (altMaxFloor u v (l/2)) (altMaxFloor u v r) from ⟨hl'.le,hu'⟩)
  have hp := (half_pos hl).trans_le ha.1
  obtain ⟨C,hC⟩ := (altMaxFloor_best u v hn hp 0).mpr he.ge
  exact ⟨a,hp,fcFace_lower (hx 0).1 (hy 0).1 u v hp hC,ha.2,he⟩

/-- One matrix and one finite set of real parameters decide feasibility
    over all positive scales. At the threshold each selected parameter
    has a common null vector for every optimum of the finite tests. -/
theorem fcFace_critical (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (a : ℝ) (C : Sq (u.W × v.W)) (T : Finset AltInterval),
      0 < a ∧ altMinimum u / altMaximum v ≤ a ∧ a ≤ altMaximum u / altMinimum v ∧
      T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      (∀ c : ℝ, 0 < c →
        (AltLevel u v c 0 C ↔ a ≤ c) ∧
        ((∃ D, AltLevel u v c 0 D) ↔ a ≤ c) ∧
        ((∃ D, AltPart u v c T 0 D) ↔ a ≤ c)) ∧
      ∀ s ∈ T, ∃ x : AltSphere u.W, ∀ D, AltPart u v a T 0 D →
        altLine u v a s D *ᵥ x.val = 0 := by
  obtain ⟨a,ha,hl,hu,hz⟩ := fcFace_root hx hy u v
  obtain ⟨r,T,hT,hn,hr,he,hx'⟩ := altBest_active hx hy u v ha
  have hb := altMaxFloor_best u v (altDomain_nonempty hx hy u v) ha
  have hzero : r = 0 :=
    (le_antisymm ((hb r).mp ((hr r).mpr le_rfl))
      ((hr _).mp ((hb _).mpr le_rfl))).trans hz
  subst r
  obtain ⟨C,hC⟩ := (hr 0).mpr le_rfl
  refine ⟨a,C,T,ha,hl,hu,hT,hn,?_,?_⟩
  · intro d hd
    have hfull (h : a ≤ d) := altLevel_mono ha h hC
    have hpart (D) (h : AltLevel u v d 0 D) : AltPart u v d T 0 D :=
      ⟨h.1,fun s _ => h.2 s⟩
    have hmin (D) (h : AltPart u v d T 0 D) : a ≤ d := by
      by_contra! hlt
      obtain ⟨b,hb',hh⟩ := altPart_stronger hd hlt h
      exact hb'.not_ge ((he b).mp ⟨D,hh⟩)
    exact ⟨⟨fun h => hmin _ (hpart _ h),hfull⟩,
      ⟨fun ⟨D,h⟩ => hmin D (hpart D h),fun h => ⟨C,hfull h⟩⟩,
      ⟨fun ⟨D,h⟩ => hmin D h,fun h => ⟨C,hpart C (hfull h)⟩⟩⟩
  · intro s hs
    obtain ⟨x,hx''⟩ := hx' s hs
    exact ⟨x,fun D h => (hx'' D h.1 h.2).trans (zero_smul _ _)⟩

end QuantumCommon
