import QuantumSpectral.WitnessCriterion

/-! The same candidate is used before taking the worst null state. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {G : Space m}

theorem point_rate_le (hs : StateFamily S) (ht : Positive.PositiveFamily T)
    (ha : A ∈ S) (r : ℝ) : strongRate {A} T r ≤ strongRate S T r :=
  Positive.rate_mono hs ht (hs.single ha) ht (fun n =>
    Positive.best_restrict hs ht (hs.single ha) (singleton_subset_iff.mpr ha)
      (Subset.refl T) n le_rfl)

theorem family_label_le (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (hg : G ∈ bareRegion T) (r : ℝ) :
    strongRate S {G} r ≤ strongRate S T r := by
  obtain ⟨Z,hz,e⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
  rw [e]
  exact (one_label_le (hs.2 Z hz) ht ct hg r).trans
    (point_rate_le hs (positive_family_of_states ht ct) hz r)

theorem family_witness (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    oneWitness S T r ↔
    ∃ A ∈ S, strongRate S T r = strongRate {A} T r ∧ oneWitness {A} T r := by
  constructor
  · rintro ⟨G,hg,h⟩
    obtain ⟨Z,hz,e⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
    have le := one_label_le (hs.2 Z hz) ht ct hg r
    have ge := point_rate_le hs (positive_family_of_states ht ct) hz r
    have eq := le_antisymm le (ge.trans_eq (h.symm.trans e))
    exact ⟨Z,hz,h.symm.trans (e.trans eq),G,hg,eq⟩
  · rintro ⟨Z,hz,e,G,hg,h⟩
    exact ⟨G,hg,le_antisymm (family_label_le hs ht cs ct hg r)
      ((e.trans h.symm).le.trans (point_rate_le hs (pos_of_bare hg) hz r))⟩

theorem universal_witness (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    (∀ S : Set (Space m), StateFamily S → IsCompact S → oneWitness S T r) ↔
      hull (singleUnion T r) = singleUnion T r := by
  rw [← all_witness_iff ht ct r]
  constructor
  · intro h Z hz
    exact h _ ⟨singleton_nonempty _,by rintro _ rfl; exact hz⟩ isCompact_singleton
  · intro h U hu cu
    obtain ⟨Z,hz,e⟩ := hardest_single hu ht cu r
    exact (family_witness hu ht cu ct r).mpr ⟨Z,hz,e,h Z (hu.2 _ hz)⟩

def oneRates (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  (fun G => strongRate S {G} r) '' bareRegion T

theorem rates_top_of_compact (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (cu : IsCompact (singleUnion T r)) :
    IsGreatest (oneRates S T r) (sSup (oneRates S T r)) := by
  let d := strongRate S T r
  let E := (Icc 0 d ×ˢ S) ×ˢ singleUnion T r
  let W : Set ((ℝ × Space m) × Space m) :=
    {u ∈ E | u.2 * u.2ᴴ = Real.exp u.1.1 • u.1.2}
  let proj (u : (ℝ × Space m) × Space m) := u.1.1
  have cw : IsCompact W := by
    have c : IsCompact E := (isCompact_Icc.prod cs).prod cu
    have z : IsClosed {u : (ℝ × Space m) × Space m |
        u.2 * u.2ᴴ = Real.exp u.1.1 • u.1.2} :=
      isClosed_eq (continuous_snd.mul continuous_snd.matrix_conjTranspose)
        ((Real.continuous_exp.comp (continuous_fst.comp continuous_fst)).smul
          (continuous_snd.comp continuous_fst))
    exact c.inter_right z
  have member (Z : Space m) (hz : Z ∈ bareRegion T) :
      ∃ v ∈ W, proj v = strongRate S {Z} r := by
    obtain ⟨D,hD,e⟩ := Positive.hardest_single hs (pos_of_bare hz) cs r
    let a := strongRate S {Z} r
    obtain ⟨Y,hy⟩ := gram_root ((hs.2 D hD).1.smul (Real.exp_pos a).le)
    have inc := (one_level (r := r) (T := T) (hs.2 D hD) hy).mpr ⟨Z,hz,e.le⟩
    have interval : a ∈ Icc 0 d := ⟨Positive.rate_nonneg hs (pos_of_bare hz) r,
      family_label_le hs ht cs ct hz r⟩
    exact ⟨((a,D),Y),⟨⟨⟨interval,hD⟩,inc⟩,hy⟩,rfl⟩
  obtain ⟨B,hb⟩ := ht.1
  have bb : B ∈ bareRegion T := ⟨(ht.2 B hb).1,fun _ _ _ => ⟨⟨B,hb⟩,le_rfl⟩⟩
  obtain ⟨v,hv,_⟩ := member _ bb
  have cp : Continuous proj := continuous_fst.comp continuous_fst
  obtain ⟨⟨⟨a,Z⟩,Y⟩,⟨⟨⟨_,hz⟩,hu⟩,hy⟩,top⟩ :=
    cw.exists_isMaxOn ⟨v,hv⟩ cp.continuousOn
  have hh : Y * Yᴴ = Real.exp a • Z := hy
  obtain ⟨U,hU,le⟩ := (one_level (T := T) (r := r) (hs.2 Z hz) hh).mp hu
  have maxim (D) (hd : D ∈ bareRegion T) : strongRate S {D} r ≤ a := by
    obtain ⟨w,hw,ew⟩ := member D hd
    exact ew.symm.le.trans (top hw)
  have g : IsGreatest (oneRates S T r) a := by
    refine ⟨⟨U,hU,le_antisymm (maxim _ hU) (le.trans
      (point_rate_le hs (pos_of_bare hU) hz r))⟩,?_⟩
    rintro _ ⟨D,hD,rfl⟩
    exact maxim _ hD
  rwa [g.csSup_eq]

end QuantumSpectral
