import QuantumSpectral.FarThresholdCompact
import QuantumSpectral.LinearPeakUnion

noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {T : Set (Space m)}

theorem commonHull_compact (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    IsCompact (commonHull T r) :=
  polynomial_hull_compact (compact_grams (augmented_compact ht ct r)
    (fun Y hy => augmented_pos ht r ⟨Y,hy⟩))

private theorem compact_flat (ht : StateFamily T) :
    IsCompact (flatStates m) := by
  have hd : StateFamily (flatStates m) :=
    ⟨ht.1.mono (fun Y hy => ht.2 Y hy),fun _ h => h⟩
  have e : closure (flatStates m) = flatStates m :=
    Subset.antisymm (fun Y h => hd.closed_family.2 Y h) subset_closure
  exact e ▸ hd.compact_closure

/-- Keep the witness as the first coordinate while closing all the trial inequalities. -/
theorem singleUnion_graph_closed (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    IsClosed {p : Space m × Space m | p.1 ∈ bareRegion T ∧
      TrialMax (fun A : ↥(augmentedTests {p.1} r) => A.val) (p.2 * p.2ᴴ)} := by
  let H := {p : Space m × Space m | p.1 ∈ bareRegion T ∧
      TrialMax (fun A : ↥(augmentedTests {p.1} r) => A.val) (p.2 * p.2ᴴ)}
  apply isClosed_of_closure_subset
  intro p hp
  have mem : p.1 ∈ bareRegion T :=
    closure_minimal (show H ⊆ Prod.fst ⁻¹' bareRegion T from fun _ h => h.1)
      ((bareRegion_compact ht ct).isClosed.preimage continuous_fst) hp
  refine ⟨mem,?_⟩
  intro n f hf
  obtain ⟨P,hP,e⟩ := hf
  let g (Z : Space m) := expectation (matTensorPow Z n) P
  have cg : Continuous g := by
    have cw : Continuous (fun Z : Space m => matTensorPow Z n) := word_continuous n
    unfold g expectation
    fun_prop
  have ne : (flatStates m).Nonempty := ht.1.mono fun Y hy => ht.2 Y hy
  obtain ⟨U,hu,top⟩ := (compact_flat ht).exists_isMaxOn ne cg.continuousOn
  let D := {q : Space m × Space m |
    g (q.2 * q.2ᴴ) ≤ max (g U) (g (Real.exp r • q.1))}
  have closed : IsClosed D := by
    apply isClosed_le
    · simp only [← Matrix.star_eq_conjTranspose]
      exact cg.comp (continuous_snd.mul continuous_snd.star)
    · exact continuous_const.max (cg.comp (continuous_fst.const_smul (Real.exp r)))
  have sub : H ⊆ D := by
    rintro ⟨G,X⟩ ⟨hG,hh⟩
    obtain ⟨⟨Y,hy⟩,le⟩ := hh n f ⟨P,hP,e⟩
    change f (X * Xᴴ) ≤ f Y at le
    rw [e _ (posSemidef_self_mul_conjTranspose X)] at le
    change g (X * Xᴴ) ≤ max (g U) (g (Real.exp r • G))
    rcases hy with h|⟨Z,hz,rfl⟩
    · rw [e Y h.1] at le
      exact le_max_of_le_left (le.trans (top h))
    · have eq : Z = G := hz
      subst Z
      rw [e _ (hG.1.smul (Real.exp_pos _).le)] at le
      exact le_max_of_le_right le
  have k : g (p.2 * p.2ᴴ) ≤ max (g U) (g (Real.exp r • p.1)) :=
    closure_minimal sub closed hp
  rw [e _ (posSemidef_self_mul_conjTranspose _)]
  rcases le_max_iff.mp k with lo|hi
  · exact ⟨⟨U,Or.inl hu⟩,lo.trans_eq (e U hu.1).symm⟩
  · refine ⟨⟨_,Or.inr ⟨p.1,rfl,rfl⟩⟩,?_⟩
    exact hi.trans_eq (e _ (mem.1.smul (Real.exp_pos _).le)).symm

theorem singleUnion_compact (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    IsCompact (singleUnion T r) := by
  let H := {p : Space m × Space m | p.1 ∈ bareRegion T ∧
      TrialMax (fun A : ↥(augmentedTests {p.1} r) => A.val) (p.2 * p.2ᴴ)}
  have sub : H ⊆ bareRegion T ×ˢ commonHull T r := fun p hp =>
    ⟨hp.1,singleUnion_subset_commonHull ht ct r
      ((singleUnion_iff_trial ht).mpr ⟨p.1,hp.1,hp.2⟩)⟩
  have both := (bareRegion_compact ht ct).prod (commonHull_compact ht ct r)
  have comp : IsCompact H := both.of_isClosed_subset (singleUnion_graph_closed ht ct r) sub
  have e : singleUnion T r = Prod.snd '' H := by
    ext X
    rw [singleUnion_iff_trial ht]
    constructor
    · rintro ⟨G,hG,hh⟩
      exact ⟨(G,X),⟨hG,hh⟩,rfl⟩
    · rintro ⟨⟨G,Y⟩,h,rfl⟩
      exact ⟨G,h.1,h.2⟩
  rw [e]
  exact comp.image continuous_snd

end QuantumSpectral

#print axioms QuantumSpectral.commonHull_compact
#print axioms QuantumSpectral.singleUnion_graph_closed
#print axioms QuantumSpectral.singleUnion_compact
