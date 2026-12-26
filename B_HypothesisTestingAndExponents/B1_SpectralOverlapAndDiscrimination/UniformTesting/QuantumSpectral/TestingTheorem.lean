import QuantumSpectral.PathFormula
import QuantumSpectral.CharacterQuotient
import QuantumSpectral.SliceCharacter
import QuantumSpectral.SharedState

/-! The general result uses precisely one analytic premise. The geometric
criterion and the upper bound on rates are also available without it. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set Filter
open scoped Topology

theorem shilov_slice (h : ShilovPrinciple) (m : ℕ) : SliceExtension m :=
  slice_of_character (character_interpolation_of_shilov h) m

theorem compact_testing (h : ShilovPrinciple)
    {I J : Type} [Nonempty I] [Nonempty J] {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius (range X) (range Y) d r)^2)) ∧
    (∀ o, (d:EReal) < compactRate X Y o r ↔ pathRadius (range X) (range Y) d r < 1) ∧
    (∀ o, compactRate X Y o r = pathRate (range X) (range Y) r) ∧
    compactRate X Y false r = compactRate X Y true r := by
  have h1 : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have h2 : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  have ext := shilov_slice h m
  exact ⟨path_limit ext kx ky (range_nonempty X) (range_nonempty Y) h1 h2 d r,
    fun o => compact_path_iff kx ky hx hy ext o d r,
    fun o => compact_path_rate kx ky hx hy ext o r,compact_agree kx ky hx hy ext r⟩

end QuantumSpectral
