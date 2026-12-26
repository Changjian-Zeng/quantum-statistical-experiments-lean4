import QuantumSpectral.FarThreshold
import QuantumSpectral.LogExact

/-! A single logarithmic prior rules out countably many zero sets. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set MeasureTheory Filter
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {E F : Set (Space m)} {M : Space m}

/-- The discarded labels need only be covered by countably many test zero sets.
The degrees may differ and there is no assumption that F is nonempty. -/
theorem omit_countable_cover (ce : IsCompact E) (cf : IsCompact F)
    (pe : ∀ B ∈ E, B.PosSemidef) (pf : ∀ B ∈ F, B.PosSemidef) (ne : E.Nonempty)
    {ι : Type} [Countable ι] (R : ι → Space m → Prop)
    (cover : ∀ B ∈ E \ F, ∃ i, R i B)
    (cuts : ∀ i, ∃ n : ℕ, ∃ f : Space m → ℝ, Trial m n f ∧ 0 < f M ∧
      ∀ B, R i B → f B = 0) (h : M ∈ bareRegion E) :
    M ∈ bareRegion F := by
  let K := ↥E
  let A : K → Space m := fun x => x.val
  let _ : Nonempty K := ne.to_subtype
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ce
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  have ka : Continuous A := continuous_subtype_val
  have pa : ∀ x, (A x).PosSemidef := fun x => pe x.val x.property
  obtain ⟨μ,hμ⟩ := (exact_log_dominance ka pa).mp h.2
  have avoid : ∀ᵐ x ∂(μ : Measure K), ∀ i, ¬ R i (A x) := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨n,f,hf,pos,z⟩ := cuts i
    have hv : (fun x => f (A x) / f M) ∈ ratios A M := ⟨n,f,hf,pos,fun _ => rfl⟩
    filter_upwards [(hμ _ hv).1] with x hx
    intro k
    rw [z _ k,zero_div] at hx
    exact (lt_irrefl _ hx)
  have keep : ∀ᵐ x ∂(μ : Measure K), A x ∈ F := by
    filter_upwards [avoid] with x hx
    by_contra out
    obtain ⟨i,hi⟩ := cover (A x) ⟨x.property,out⟩
    exact hx i hi
  obtain ⟨x,hx⟩ := keep.exists
  let L := ↥F
  let B : L → Space m := fun y => y.val
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp cf
  let _ : Nonempty L := ⟨⟨A x,hx⟩⟩
  have kb : Continuous B := continuous_subtype_val
  have pb : ∀ y, (B y).PosSemidef := fun y => pf y.val y.property
  refine ⟨h.1,?_⟩
  intro n f hf
  obtain ⟨y,_,top⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := L))
    (hf.continuous kb pb).continuousOn
  refine ⟨y,(exact_log_trials ka pa μ hμ n f hf).trans ?_⟩
  have upper : ∀ᵐ w ∂(μ : Measure K), f (A w) ≤ f (B y) := by
    filter_upwards [keep] with w hw
    exact top (mem_univ (⟨A w,hw⟩ : L))
  have int : Integrable (fun w => f (A w)) (μ : Measure K) :=
    (hf.continuous ka pa).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae int (integrable_const (f (B y))) upper

theorem omit_countable (ce : IsCompact E) (cf : IsCompact F)
    (pe : ∀ B ∈ E, B.PosSemidef) (pf : ∀ B ∈ F, B.PosSemidef) (ne : E.Nonempty)
    (d : (E \ F).Countable)
    (cuts : ∀ B ∈ E \ F, ∃ f : Space m → ℝ, Trial m 1 f ∧ 0 < f M ∧ f B = 0)
    (h : M ∈ bareRegion E) : M ∈ bareRegion F := by
  let _ : Countable ↥(E \ F) := d
  apply omit_countable_cover ce cf pe pf ne (fun i : ↥(E \ F) => fun B => B = i.val)
    (fun B hB => ⟨⟨B,hB⟩,rfl⟩) _ h
  intro i
  obtain ⟨f,hf,p,z⟩ := cuts i.val i.property
  exact ⟨1,f,hf,p,fun B hB => hB.symm ▸ z⟩

end QuantumSpectral

#print axioms QuantumSpectral.omit_countable_cover
#print axioms QuantumSpectral.omit_countable
