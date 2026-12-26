import ArcCriterion
import ArcNecessary
noncomputable section
namespace ArcForms
open SlopeForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

variable [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hnz hny h₀ h₁ hm

include hz hy

theorem strict_iff_square (u : Charts Z) (v : Charts B) (nn : 0 ≤ R)
    (p : Nonempty u.F → DirectRows u v hz hy R) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) ↔ SquareRate Z B R :=
  ⟨strict_square hz hy hnz hny nn,fun sq _ =>
    rate_from_phase hz hy hnz hny h₀ h₁ hm ((direct_guard hm u v).mpr ⟨sq,p⟩)⟩

theorem exact_steps (u : Charts Z) (v : Charts B)
    (nn : 0 ≤ R) (sq : SquareRate Z B R) (t : SharpSquare Z B R)
    (p : Nonempty u.F → StepRows u v hz hy R) :
    IsLUB (blockSlopes (plainBlocks Z B)) R ∧ IsLUB (eventualRates (plainBlocks Z B)) R ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 R) :=
  exact_of_phase hz hy hnz hny h₀ h₁ hm nn t ((guarded_iff hm u v).mpr ⟨sq,p⟩)

theorem exact_direct (u : Charts Z) (v : Charts B)
    (ne : (squareValues Z B).Nonempty)
    (p : Nonempty u.F → DirectRows u v hz hy (sInf (squareValues Z B))) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sInf (squareValues Z B)) ∧ IsLUB (eventualRates (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sInf (squareValues Z B))) := by
  obtain ⟨nn,sq,t⟩ := square_infimum hz hnz ne
  exact exact_of_phase hz hy hnz hny h₀ h₁ hm nn t ((direct_guard hm u v).mpr ⟨sq,p⟩)

theorem exact_direct_limit (u : Charts Z) (v : Charts B)
    (ne : (squareValues Z B).Nonempty) {f : ℕ → ℝ}
    (t : Tendsto f atTop (𝓝 (sInf (squareValues Z B))))
    (p : Nonempty u.F → ∀ᶠ n in atTop, DirectRows u v hz hy (f n)) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sInf (squareValues Z B)) ∧ IsLUB (eventualRates (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sInf (squareValues Z B))) :=
  exact_direct hz hy hnz hny h₀ h₁ hm u v ne (fun h => direct_limit t (p h))

end ArcForms
#print axioms ArcForms.strict_iff_square
#print axioms ArcForms.exact_steps
#print axioms ArcForms.exact_direct
#print axioms ArcForms.exact_direct_limit
