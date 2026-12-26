import QuantumSpectral.GramNorm
import QuantumSpectral.GramFactor
import QuantumSpectral.GramRadius

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m : ℕ} {S T : Set (Space m)}

theorem gram_balls (ps : ∀ A ∈ S, A.PosSemidef) : gramSet S = operatorBalls S := by
  ext X
  have e (A : Space m) (ha : A ∈ S) : X*Xᴴ ≤ A ↔
      ∃ C : Space m, ‖C‖ ≤ 1 ∧ X = CFC.sqrt A * C := by
    have h := gram_factor X (CFC.sqrt A)
    have eh : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian
    simp only [eh,CFC.sqrt_mul_sqrt_self _ (ps _ ha).nonneg,gram_contraction] at h
    exact h
  exact ⟨fun ⟨A,ha,h⟩ => ⟨A,ha,(e A ha).mp h⟩,fun ⟨A,ha,h⟩ => ⟨A,ha,(e A ha).mpr h⟩⟩

def ballScales (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {u | 0 < u ∧ ∃ X : Space m, X*Xᴴ ∈ S ∧
    u⁻¹ • X ∈ hull (operatorBalls (augmentedTests T r))}

theorem ball_formula (hs : StateFamily S) (ht : Positive.PositiveFamily T)
    (cs : IsCompact S) (r : ℝ) :
    IsLeast (ballScales S T r) (Real.exp (-(strongRate S T r)/2)) ∧
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
      Tendsto (fun n : ℕ => -Real.log (bestSuccess S T n (u n)) / n) atTop
        (𝓝 (-2 * Real.log (sInf (ballScales S T r)))) := by
  have eq : ballScales S T r = Positive.dilations S T r := by
    unfold ballScales Positive.dilations
    rw [gram_balls (S := augmentedTests T r) (fun Y hy => Positive.augmented_pos ht r ⟨Y,hy⟩)]
  rw [eq]
  exact ⟨Positive.least_dilation hs ht cs r,(Positive.gram_formula hs ht cs r).2.2⟩

end QuantumSpectral
