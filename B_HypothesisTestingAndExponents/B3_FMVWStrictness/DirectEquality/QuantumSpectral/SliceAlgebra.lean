import QuantumSpectral.PolyWord
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set

def Approximable (K : Set (Space m)) (f : Space m → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Space m → ℂ, Poly p ∧ ∀ Z ∈ K, ‖p Z - f Z‖ ≤ ε

abbrev TraceSlice (K : Set (Space m)) (t : ℝ) :=
  {Z : Space m // Z ∈ K ∧ Z.trace = (t:ℂ)}

def ExtendsSlice (K : Set (Space m)) (t : ℝ) (U : Set (TraceSlice K t)) : Prop :=
  ∃ f : Space m → ℂ, Approximable K f ∧
    (∀ Z ∈ U, f Z.val = 0) ∧ ∀ Z : TraceSlice K t, Z ∉ U → f Z.val = 1

/-- The only analytic input to the path-to-test implication. -/
def SliceExtension (m : ℕ) : Prop :=
  ∀ K : Set (Space m), IsCompact K → hull K = K →
    ∀ t : ℝ, 0 < t → ∀ U : Set (TraceSlice K t), IsClopen U → ExtendsSlice K t U

theorem subset_hull (K : Set (Space m)) : K ⊆ hull K :=
  fun _ h _ _ _ bound => bound _ h

theorem hull_idem (K : Set (Space m)) : hull (hull K) = hull K := by
  refine Set.Subset.antisymm ?_ (subset_hull _)
  intro Z hz f hf b h
  exact hz f hf b (fun W hw => hw f hf b h)

def BoundedSplit (A B : Set (Space m)) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ f : Space m → ℂ, Poly f ∧
    (∀ Z ∈ A, ‖f Z‖ ≤ C) ∧ (∀ Z ∈ B, ‖1-f Z‖ ≤ C) ∧
    (∀ Z ∈ A, Z.trace = (t:ℂ) → ‖f Z‖ ≤ ε) ∧
    (∀ Z ∈ B, Z.trace = (t:ℂ) → ‖1-f Z‖ ≤ ε)

end QuantumSpectral
