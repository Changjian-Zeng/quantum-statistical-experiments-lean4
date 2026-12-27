import OuterComparison.OuterGeometry

/-! Joint closure of all row tests for a family of exterior blocks.
Each test reads only the block assigned to its own row. -/
namespace QuantumCommon
open Matrix QCert
open scoped Matrix.Norms.L2Operator

variable {J τ G : Type} [Fintype J] [DecidableEq J]

theorem outer_group_closed (Q R : Sq J) (Y : τ → Sq J) (p : τ → ℝ) (g : τ → G) :
    IsClosed {r : ℝ | 0 ≤ r ∧ ∃ D : G → Sq J, (∀ a, D a ∈ outerDomain Q) ∧
      ∀ i (E : Sq J), BinaryEffect E →
        ((outerMix R (p i) (D (g i)) - Y i) * E).trace.re ≤ r} := by
  let : CompactSpace (outerDomain Q) := isCompact_iff_compactSpace.mp (outer_domain_compact Q)
  let S := {v : ℝ × (G → outerDomain Q) | 0 ≤ v.1 ∧ ∀ i (E : Sq J), BinaryEffect E →
    ((outerMix R (p i) (v.2 (g i)).val - Y i) * E).trace.re ≤ v.1}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const continuous_fst).inter
      (isClosed_iInter fun i => isClosed_iInter fun E => isClosed_iInter fun _ =>
        isClosed_le ?_ continuous_fst)
    unfold outerMix
    fun_prop
  refine Eq.mpr (congrArg IsClosed ?_) (isClosedMap_fst_of_compactSpace _ hs)
  ext r
  constructor
  · rintro ⟨hr,D,hD,h⟩
    exact ⟨(r,fun a => ⟨D a,hD a⟩),⟨hr,h⟩,rfl⟩
  · rintro ⟨⟨r,D⟩,⟨hr,h⟩,rfl⟩
    exact ⟨hr,fun a => (D a).val,fun a => (D a).property,h⟩

end QuantumCommon
