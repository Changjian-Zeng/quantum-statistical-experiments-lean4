import QuantumCommon.AltHellyGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- A common optimal grid can be used for all thresholds, for feasibility,
    and for strict rational certificates. At a selected grid point all
    channels optimal for either grid share a lowest eigenvector. -/
theorem altGrid_exact (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) (ht : T.Nonempty) :
    ∃ (r : ℝ) (S : Finset ℚ), S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
      ((∃ C, WinSDP u v c T C) ↔ ∃ C, WinSDP u v c S C) ∧
      (AltFails u v c T ↔ r < 0) ∧ (AltFails u v c S ↔ r < 0) ∧
      (∀ t, (∃ Ψ : CPTPMap u.W v.W, AltGridShift u v c T t (choiOnPairs Ψ.toLinearMap)) ↔ t ≤ r) ∧
      (∀ t, (∃ Ψ : CPTPMap u.W v.W, AltGridShift u v c S t (choiOnPairs Ψ.toLinearMap)) ↔ t ≤ r) ∧
      ∀ z ∈ S, ∃ e : AltSphere u.W, ∀ Ψ : CPTPMap u.W v.W,
        (AltGridShift u v c T r (choiOnPairs Ψ.toLinearMap) ∨
         AltGridShift u v c S r (choiOnPairs Ψ.toLinearMap)) →
        altMatrix u v c z (choiOnPairs Ψ.toLinearMap) *ᵥ e.val = r • e.val := by
  obtain ⟨r,S,hst,hs,hc,hl,hr,he⟩ := altGridShift_reduction (hx 0).1 (hy 0).1 u v
    (altDomain_nonempty hx hy u v) c T ht
  refine ⟨r,S,hst,hs,hc,?_,altGridShift_fails (hx 0).1 (hy 0).1 u v c T hl,
    altGridShift_fails (hx 0).1 (hy 0).1 u v c S hr,
    fun t => (altGridShift_channels u v c T t).symm.trans (hl t),
    fun t => (altGridShift_channels u v c S t).symm.trans (hr t),?_⟩
  · simpa only [altGridShift_zero] using (hl 0).trans (hr 0).symm
  · intro z hz
    obtain ⟨e,h⟩ := he z hz
    refine ⟨e,fun Ψ hΨ => h _ ?_⟩
    rcases hΨ with hΨ | hΨ
    · exact ⟨hΨ.1,fun a ha => hΨ.2 a (hst ha)⟩
    exact hΨ

end QuantumCommon
