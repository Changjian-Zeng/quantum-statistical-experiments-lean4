import QuantumCommon.AltPart

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- One channel works for every feasible scale. One finite set of real
    parameters decides feasibility for every scale; its elements may
    include the logarithmic and endpoint tests. -/
theorem altCritical (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (p : ℝ) (Ψ : CPTPMap u.W v.W) (T : Finset AltInterval),
      1 ≤ p ∧ p ≤ altScale u v ∧ T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      (∀ c : ℝ, 1 ≤ c →
        (WinMeets u v Ψ c ↔ p ≤ c) ∧ ((∃ Φ, WinMeets u v Φ c) ↔ p ≤ c) ∧
        ((∃ C, AltPart u v c T 0 C) ↔ p ≤ c)) ∧
      (1 < p → ∀ s ∈ T, ∃ x : AltSphere u.W,
        ∀ C, AltPart u v p T 0 C → altLine u v p s C *ᵥ x.val = 0) := by
  obtain ⟨p,hp,hu,hz,ht⟩ := altScale_threshold hx hy u v
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨Ψ,hΨ⟩ := (ht p hp).1.mpr le_rfl
  obtain ⟨r,T,hT,hcard,hr,he,ha⟩ := altBest_active hx hy u v hp0
  have hzero (h : 1 < p) : r = 0 := by
    have h' := altMaxFloor_best u v (altDomain_nonempty hx hy u v) hp0
    exact (le_antisymm ((h' r).mp ((hr r).mpr le_rfl))
      ((hr _).mp ((h' _).mpr le_rfl))).trans (hz.resolve_left h.ne')
  refine ⟨p,Ψ,T,hp,hu,hT,hcard,?_,?_⟩
  · intro d hd
    have hm (h : p ≤ d) := altLevel_mono hp0 h
      ((altLevel_channel (hx 0).1 (hy 0).1 u v hp Ψ).mpr hΨ)
    refine ⟨⟨fun h => (ht d hd).1.mp ⟨_,h⟩,fun h =>
      (altLevel_channel (hx 0).1 (hy 0).1 u v hd Ψ).mp (hm h)⟩,(ht d hd).1,⟨?_,?_⟩⟩
    · rintro ⟨C,hC⟩
      by_contra! hlt
      obtain ⟨a,ha,h⟩ := altPart_stronger (zero_lt_one.trans_le hd) hlt hC
      exact ha.not_ge (((he a).mp ⟨C,h⟩).trans_eq (hzero (hd.trans_lt hlt)))
    · exact fun h => ⟨_,(hm h).1,fun s _ => (hm h).2 s⟩
  · intro h s hs
    obtain ⟨x,hx'⟩ := ha s hs
    rw [hzero h] at hx'
    exact ⟨x,fun C h => (hx' C h.1 h.2).trans (zero_smul _ _)⟩

end QuantumCommon
