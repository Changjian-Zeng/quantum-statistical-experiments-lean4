import RotationGeometry
import LineFamilies
import CoupledPaths

noncomputable section
namespace LieMemory
open Matrix Topology Filter
variable {k d : ℕ} {S : Coordinates k → ℂ → Space d}

section
open scoped Matrix.Norms.Frobenius

def axialSeparation (S : Coordinates k → ℂ → Space d) (ρ : Space d) (δ c : ℝ) :=
  SeparatedOn (rotated (boundaryMotion S) ρ) 0 δ c

theorem axial_arrays (hs : normalizedField S)
    (hh : ∀ x, (doubledField S x).IsHermitian)
    (sm : ContDiffAt ℝ 2 (fun y : ℝ × Coordinates k =>
      fun i j => S y.2 (Complex.I*y.1) i j) (0,0))
    {L ρ : Space d} {Y : Fin k → Space d}
    (li : LinearIndependent ℝ (fun i => action (Y i) ρ))
    (he : ∀ᶠ x in 𝓝 (0 : Coordinates k), doubledField S x = L + ∑ i, x i • Y i) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ axialSeparation S ρ δ c := by
  let A := fun x => (1/2:ℝ) • doubledField S x
  let B := fun i => (1/2:ℝ) • Y i
  have scale (i : Fin k) : action (B i) ρ = (1/2:ℝ) • action (Y i) ρ := by
    unfold B
    rw [action_reverse,map_smul,← smul_neg,← action_reverse]
  have li' : LinearIndependent ℝ (fun i => action (B i) ρ) := by
    simp only [scale]
    exact li.units_smul (fun _ => Units.mk0 (1/2:ℝ) (by norm_num))
  have v (x : Coordinates k) : HasDerivAt (S x) (A x) 0 := by
    unfold A
    rw [doubledField,two_smul ℂ,smul_add,← add_smul]
    norm_num
    exact (hs x).2.hasDerivAt
  have dv : HasFDerivAt A (tangent B) 0 := by
    refine ((tangent B).hasFDerivAt.const_add ((1/2:ℝ) • L)).congr_of_eventuallyEq ?_
    filter_upwards [he] with x hx
    change (1/2:ℝ) • doubledField S x = (1/2:ℝ) • L + ∑ i, x i • B i
    rw [hx,smul_add,Finset.smul_sum]
    simp only [B,smul_comm (1/2:ℝ)]
  let M : (Fin d → Fin d → ℂ) →L[ℝ] Space d :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have m : ContDiffAt ℝ 2 (boundaryMotion S).uncurry (0,0) :=
    M.contDiff.contDiffAt.comp (0,0) sm
  refine path_separation (L := A) li' m ?_ (fun x => imaginary_velocity (v x)) ?_ dv
  · intro x
    simp [boundaryMotion,(hs x).1]
  · intro x
    exact (hh x).smul (star_trivial (1/2:ℝ))

end

open scoped Matrix.Norms.L2Operator

theorem axial_separation (hs : normalizedField S)
    (hh : ∀ x, (doubledField S x).IsHermitian)
    (sm : ContDiffAt ℝ 2 (fun y : ℝ × Coordinates k =>
      S y.2 (Complex.I*y.1)) (0,0))
    {L ρ : Space d} {Y : Fin k → Space d}
    (li : LinearIndependent ℝ (fun i => action (Y i) ρ))
    (he : ∀ᶠ x in 𝓝 0, doubledField S x = L + tangent Y x) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ axialSeparation S ρ δ c := by
  let M : Space d →L[ℝ] (Fin d → Fin d → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toLinearMap.toContinuousLinearMap
  exact axial_arrays hs hh (M.contDiff.contDiffAt.comp (0,0) sm) li he

end LieMemory
