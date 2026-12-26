import QuantumSpectral.GroupsSupport

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {B M : Space d}

theorem flat_space_compact (d : ℕ) : IsCompact (flatStates d) := by
  rcases (flatStates d).eq_empty_or_nonempty with e|ne
  · rw [e]; exact isCompact_empty
  have hd : StateFamily (flatStates d) := ⟨ne,fun _ h => h⟩
  have eq : closure (flatStates d) = flatStates d :=
    Set.Subset.antisymm (fun _ h => hd.closed_family.2 _ h) subset_closure
  exact eq ▸ hd.compact_closure

/-- The marked label supplies the zero case even in dimension zero. -/
theorem single_flat_label (pb : B.PosSemidef) (pm : M.PosSemidef) (ht : M.trace.re ≤ 1) :
    ∃ A ∈ flatStates d ∪ {B}, M ≤ A := by
  by_cases e : M = 0
  · exact ⟨B,Or.inr rfl,e.le.trans pb.nonneg⟩
  have t := Complex.nonneg_iff.mp pm.trace_nonneg
  have pos : 0 < M.trace.re := lt_of_le_of_ne t.1 (fun h =>
    e (pm.trace_eq_zero_iff.mp (Complex.ext h.symm t.2.symm)))
  let X := M.trace.re⁻¹ • M
  have hx := pm.smul (inv_pos.mpr pos).le
  refine ⟨X,Or.inl ⟨hx,?_⟩,?_⟩
  · have eq : M.trace = (M.trace.re : ℂ) := Complex.ext rfl t.2.symm
    unfold X
    rw [trace_smul,Complex.real_smul,Complex.ofReal_inv]
    exact (congrArg (fun z : ℂ => (M.trace.re : ℂ)⁻¹ * z) eq).trans
      (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne'))
  · have fix : M.trace.re • X = M := by
      unfold X
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    have p : ((1 - M.trace.re) • X).PosSemidef := hx.smul (sub_nonneg.mpr ht)
    rw [sub_smul,one_smul,fix] at p
    exact Matrix.le_iff.mpr p

theorem single_flat_member (pb : B.PosSemidef) (pm : M.PosSemidef)
    (ht : M.trace.re ≤ 1) : M ∈ bareRegion (flatStates d ∪ {B}) := by
  obtain ⟨A,hA,le⟩ := single_flat_label pb pm ht
  have pa : A.PosSemidef := by
    rcases hA with h|h
    · exact h.1
    · exact (show A = B from h).symm ▸ pb
  exact ⟨pm,fun _ _ hf => ⟨⟨A,hA⟩,hf.order pm pa le⟩⟩

theorem single_gram_balls (pb : B.PosSemidef) :
    gramSet (flatStates d ∪ {B}) =
      {X : Space d | sq X ≤ 1} ∪ {X | X*Xᴴ ≤ B} := by
  ext X
  constructor
  · rintro ⟨Y,hY,le⟩
    rcases hY with h|rfl
    · exact Or.inl ((sq_le_of_gram le).trans_eq (by rw [h.2,Complex.one_re]))
    · exact Or.inr le
  · rintro (h|h)
    · exact single_flat_label pb (posSemidef_self_mul_conjTranspose X)
        (by rw [Matrix.trace_mul_comm]; exact h)
    · exact ⟨B,Or.inr rfl,h⟩

theorem single_gram_iff (pb : B.PosSemidef) (X : Space d) :
    X ∈ hull (gramSet (flatStates d ∪ {B})) ↔ X*Xᴴ ∈ bareRegion (flatStates d ∪ {B}) := by
  have cs : IsCompact (flatStates d ∪ {B}) := (flat_space_compact d).union isCompact_singleton
  have ne : (flatStates d ∪ {B}).Nonempty := ⟨B,Or.inr rfl⟩
  have pos : ∀ Y ∈ flatStates d ∪ {B}, Y.PosSemidef := by
    rintro Y (hy|rfl)
    · exact hy.1
    · exact pb
  rw [gram_hull ne cs pos]
  exact ⟨fun h => ⟨posSemidef_self_mul_conjTranspose _,h⟩,fun h => h.2⟩

end QuantumSpectral

#print axioms QuantumSpectral.flat_space_compact
#print axioms QuantumSpectral.single_flat_label
#print axioms QuantumSpectral.single_flat_member
#print axioms QuantumSpectral.single_gram_balls
#print axioms QuantumSpectral.single_gram_iff
