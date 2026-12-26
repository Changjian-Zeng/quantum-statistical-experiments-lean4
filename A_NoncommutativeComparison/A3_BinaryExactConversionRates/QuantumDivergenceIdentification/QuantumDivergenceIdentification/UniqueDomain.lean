import QuantumDivergenceIdentification.Witnesses

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor

theorem unique_domain {f : Rows → ℝ≥0∞} (d : Physical f) :
    ∃! r : Region, ∀ y, f y ≠ ⊤ ↔ belongs (profile y) r := by
  obtain ⟨x,hx⟩ := seven_domains d
  refine ⟨shape (profile x),hx,?_⟩
  intro r hr
  obtain ⟨z,rfl⟩ := all_shapes r
  have eq (y : Rows) : profile z ≤ profile y ↔ profile x ≤ profile y := by
    rw [profile_iff (admissible z) (admissible y),profile_iff (admissible x) (admissible y),
      ← hr,← hx]
  exact congrArg shape (le_antisymm ((eq x).mpr le_rfl) ((eq z).mp le_rfl))

theorem trivial_zero {f : Rows → ℝ≥0∞} (d : Physical f) (x : Rows)
    (e : x.val 0 = x.val 1) : f x = 0 := d.trivial x e

end QuantumDivergenceIdentification
