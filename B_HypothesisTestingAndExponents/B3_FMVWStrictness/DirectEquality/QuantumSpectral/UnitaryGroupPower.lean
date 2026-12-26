import QuantumSpectral.UnitarySpan
import Mathlib.Topology.Algebra.Star.Unitary

/-! The compact group of unitary tensor powers. -/
noncomputable section

namespace QuantumSpectral
open Matrix Set ZeroInterDuality

def unitaryPowers (m n : ℕ) : Set (Space (m^n)) :=
  Set.range fun U : Matrix.unitaryGroup (Fin m) ℂ => matTensorPow U.val n

theorem tensor_one (m n : ℕ) : matTensorPow (1 : Space m) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change matTensor (matTensorPow (1 : Space m) n) (1 : Space m) = 1
    rw [ih, matTensor_one]

theorem unitaryPowers_one (m n : ℕ) : 1 ∈ unitaryPowers m n :=
  ⟨1, tensor_one m n⟩

theorem unitaryPowers_nonempty (m n : ℕ) : (unitaryPowers m n).Nonempty :=
  ⟨1, unitaryPowers_one m n⟩

open scoped Matrix.Norms.Frobenius in
theorem unitaryPowers_compact (m n : ℕ) : IsCompact (unitaryPowers m n) := by
  have hc : IsCompact (Matrix.unitaryGroup (Fin m) ℂ : Set (Space m)) := by
    apply (isCompact_closedBall (0 : Space m) (Real.sqrt m)).of_isClosed_subset
      isClosed_unitary
    intro U hu
    have h : Uᴴ * U = 1 := hu.1
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg U),
      ← frobenius_square]
    simp [sq, h]
  let _ : CompactSpace (Matrix.unitaryGroup (Fin m) ℂ) := isCompact_iff_compactSpace.mp hc
  exact isCompact_range ((word_continuous n).comp continuous_subtype_val)

theorem unitaryPowers_mul (m n : ℕ) :
    ∀ g ∈ unitaryPowers m n, ∀ h ∈ unitaryPowers m n, g * h ∈ unitaryPowers m n := by
  rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
  exact ⟨U * V, word_mul U.val V.val n⟩

theorem unitaryPowers_unitary (m n : ℕ) :
    ∀ g ∈ unitaryPowers m n, gᴴ * g = 1 := by
  rintro _ ⟨U, rfl⟩
  have h : U.valᴴ * U.val = 1 := U.property.1
  rw [word_adj, ← word_mul, h, tensor_one]

theorem unitaryPowers_subset (m n : ℕ) :
    unitaryPowers m n ⊆ (wordSpan (Set.univ : Set (Space m)) n : Set (Space (m^n))) := by
  rintro _ ⟨U, rfl⟩
  exact Submodule.subset_span ⟨⟨U.val, mem_univ _⟩, rfl⟩

theorem unitaryPowers_span (m n : ℕ) :
    Submodule.span ℂ (unitaryPowers m n) = wordSpan (Set.univ : Set (Space m)) n := by
  refine le_antisymm (Submodule.span_le.mpr (unitaryPowers_subset m n)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨X, rfl⟩
  exact unitary_span X.val n

end QuantumSpectral
