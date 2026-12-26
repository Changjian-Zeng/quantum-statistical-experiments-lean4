import QuantumSpectral.FarThresholdCompact
import QuantumSpectral.FarThresholdCount
import QuantumSpectral.MetricGapPure

/-! Removing at most countably many pure labels from domination in every tensor degree. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {U T : Set (Space m)} {G : Space m}

theorem bare_normalize (ht : StateFamily T) (hg : G ∈ bareRegion T) (nz : G ≠ 0) :
    ∃ A ∈ flatStates m, ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ G = a • A := by
  have t := Complex.nonneg_iff.mp hg.1.trace_nonneg
  have pos : 0 < G.trace.re := lt_of_le_of_ne t.1 (fun e =>
    nz (hg.1.trace_eq_zero_iff.mp (Complex.ext e.symm t.2.symm)))
  have e : G.trace = (G.trace.re : ℂ) := Complex.ext rfl t.2.symm
  refine ⟨G.trace.re⁻¹ • G,⟨hg.1.smul (inv_pos.mpr pos).le,?_⟩,G.trace.re,pos,
    bareRegion_trace ht hg,?_⟩
  · rw [trace_smul,Complex.real_smul,Complex.ofReal_inv]
    exact (congrArg (fun z : ℂ => (G.trace.re : ℂ)⁻¹ * z) e).trans
      (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne'))
  · rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

theorem bareRegion_peel (ht : StateFamily T) (ct : IsCompact T) (sub : U ⊆ T)
    (cu : IsCompact U) (nu : U.Nonempty) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B*B=B) (hg : G ∈ bareRegion T) :
    G ∈ bareRegion U ∨ ∃ B ∈ T \ U, G ≤ B := by
  by_cases z : G = 0
  · left
    obtain ⟨B,hb⟩ := nu
    have pb := (ht.2 B (sub hb)).1
    exact ⟨hg.1,fun _ _ hf => ⟨⟨B,hb⟩,hf.order hg.1 pb (z.le.trans pb.nonneg)⟩⟩
  obtain ⟨A,ha,a,pos,le,e⟩ := bare_normalize ht hg z
  by_cases hA : A ∈ T \ U
  · right
    refine ⟨A,hA,Matrix.le_iff.mpr ?_⟩
    have k := ha.1.smul (sub_nonneg.mpr le)
    rw [sub_smul,one_smul] at k
    rwa [e]
  left
  apply omit_countable ct cu (fun B hb => (ht.2 B hb).1)
    (fun B hb => (ht.2 B (sub hb)).1) ht.1 co _ hg
  intro B hb
  have ne : A ≠ B := fun h => hA (h.symm ▸ hb)
  obtain ⟨f,hf,gt,zero⟩ := pure_cut ha (ht.2 B hb.1) (pure B hb) ne pos
    (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [one_smul] at zero
  exact ⟨f,hf,e.symm ▸ gt,zero⟩

theorem bareRegion_peel_iff (ht : StateFamily T) (ct : IsCompact T) (sub : U ⊆ T)
    (cu : IsCompact U) (nu : U.Nonempty) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B*B=B) :
    G ∈ bareRegion T ↔ G ∈ bareRegion U ∨ ∃ B ∈ T \ U, G.PosSemidef ∧ G ≤ B := by
  constructor
  · intro hg
    rcases bareRegion_peel ht ct sub cu nu co pure hg with h | ⟨B,hb,le⟩
    · exact Or.inl h
    · exact Or.inr ⟨B,hb,hg.1,le⟩
  · rintro (h | ⟨B,hb,pg,le⟩)
    · refine ⟨h.1,?_⟩
      intro n f hf
      obtain ⟨Z,hz⟩ := h.2 n f hf
      exact ⟨⟨Z.val,sub Z.property⟩,hz⟩
    · exact ⟨pg,fun _ _ hf => ⟨⟨B,hb.1⟩,hf.order pg (ht.2 B hb.1).1 le⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.bare_normalize
#print axioms QuantumSpectral.bareRegion_peel
#print axioms QuantumSpectral.bareRegion_peel_iff
