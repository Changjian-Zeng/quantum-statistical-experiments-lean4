import TripleCutoff
import PowerTilt
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
variable {Y : I → Mat H} {C : ℝ}

def pairBound (hf : ∀ i, IsFaithfulState (Y i)) (C : ℝ) :=
  ∀ i j, i ≠ j → ∃ s ∈ Set.Icc (0:ℝ) 1,
    quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian s ≤ exp (-C)

omit [Fintype I] in
theorem compatible_bound (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y)
    (hc : 0 < C) (hb : pairBound hf C) : localBound Y C := by
  intro s hs
  obtain ⟨p,U,c⟩ := chart_exists (X := Y ∘ s) (fun i => hf (s i)) (hd.comp hs.1) hs.2
  refine ⟨p,U,c,fun i j ne => ?_⟩
  obtain ⟨t,ht,h⟩ := hb (s i) (s j) (hs.1.ne ne)
  rw [moment_chart c (i := i) (j := j)] at h
  have lt := h.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,h⟩
  · intro e
    subst t
    simp [tilt,c.total] at lt
  · intro e
    subst t
    simp [tilt,c.total] at lt

theorem quantum_cutoff (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y)
    (hc : 0 < C) (hb : pairBound hf C) :
    ∃ η > 0, ∀ s : Fin 3 → I, compatible Y s → Excluded (Y ∘ s) C η :=
  uniform_cutoff (compatible_bound hf hd hc hb)

theorem family_cutoff (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y) :
    ∃ C > 0, ∃ η > 0, ∀ s : Fin 3 → I, compatible Y s → Excluded (Y ∘ s) C η := by
  classical
  have a : ∀ᶠ C in 𝓝 (0:ℝ), localBound Y C := by
    unfold localBound
    rw [eventually_all]
    intro s
    by_cases hs : compatible Y s
    · obtain ⟨p,U,c⟩ := chart_exists (X := Y ∘ s) (fun i => hf (s i)) (hd.comp hs.1) hs.2
      obtain ⟨D,hD,g⟩ := least_exists c.positive c.total c.distinct
      filter_upwards [gt_mem_nhds hD] with C h _
      refine ⟨p,U,c,fun i j ne => ?_⟩
      obtain ⟨t,l,r,b⟩ := g.1 i j ne
      exact ⟨t,l,r,b.trans (Real.exp_le_exp.mpr (neg_le_neg h.le))⟩
    exact Eventually.of_forall fun _ he => False.elim (hs he)
  obtain ⟨C,hc,h⟩ := ((show ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z from self_mem_nhdsWithin).and
    (a.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨C,hc,uniform_cutoff h⟩

end MultipleDecisions
