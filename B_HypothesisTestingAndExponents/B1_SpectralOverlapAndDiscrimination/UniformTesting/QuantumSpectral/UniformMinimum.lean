import QuantumSpectral.UniformFormula
import QuantumSpectral.UniformContinuous
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S T : Set (Space m)}

theorem hoeffding_lower_psd (hs : ∀ X ∈ S, X.PosSemidef) (ht : ∀ Y ∈ T, Y.PosSemidef)
    (r : ℝ) :
    LowerSemicontinuous fun p : S × T => hoeffding p.1.val p.2.val r := by
  intro p u hu
  obtain ⟨d,ud,hd⟩ := EReal.exists_between_coe_real hu
  simp only [hoeffding,lt_iSup_iff,exists_prop] at hd
  obtain ⟨t,h,lt⟩ := hd
  have small := (valueAt_iff _ _ _ _ h.1).mp lt
  have lift : Continuous (fun z : S × T => (z.1.val,z.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have c := (pair_moment_continuous hs ht d r h).comp_continuous lift
    fun z => ⟨z.1.property,z.2.property⟩
  filter_upwards [(c.tendsto p).eventually_lt_const small] with z hz
  refine ud.trans ?_
  simp only [hoeffding,lt_iSup_iff,exists_prop]
  exact ⟨t,h,(valueAt_iff _ _ _ _ h.1).mpr hz⟩

private theorem minimum_of_range {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {I J : Type} [Nonempty I] [Nonempty J] {X : I → E} {Y : J → F}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y)) (f : E → F → EReal)
    (h : LowerSemicontinuous fun p : range X × range Y => f p.1.val p.2.val) :
    ∃ i j, (⨅ a, ⨅ b, f (X a) (Y b)) = f (X i) (Y j) := by
  have : CompactSpace (range X) := isCompact_iff_compactSpace.mp kx
  have : CompactSpace (range Y) := isCompact_iff_compactSpace.mp ky
  have : Nonempty (range X) := (range_nonempty X).to_subtype
  have : Nonempty (range Y) := (range_nonempty Y).to_subtype
  obtain ⟨⟨x,y⟩,_,lowest⟩ := (h.lowerSemicontinuousOn univ).exists_isMinOn
    univ_nonempty isCompact_univ
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨j,hj⟩ := y.property
  refine ⟨i,j,le_antisymm ((iInf_le (fun a => ⨅ b, f (X a) (Y b)) i).trans (iInf_le (fun b => f (X i) (Y b)) j)) (le_iInf fun a => le_iInf fun b => ?_)⟩
  rw [hi,hj]
  exact lowest (show ((⟨X a, mem_range_self a⟩,⟨Y b,mem_range_self b⟩) :
    range X × range Y) ∈ univ from mem_univ _)

/-- The least pair exponent is achieved also when it is an infinite value.
Neither family needs to commute internally for this assertion. -/
theorem hoeffding_minimum {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (r : ℝ) :
    ∃ i j, (⨅ a, ⨅ b, hoeffding (X a) (Y b) r) = hoeffding (X i) (Y j) r :=
  minimum_of_range kx ky (fun A B => hoeffding A B r)
    (hoeffding_lower_psd (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) r)

end QuantumSpectral

#print axioms QuantumSpectral.hoeffding_lower_psd
#print axioms QuantumSpectral.hoeffding_minimum
