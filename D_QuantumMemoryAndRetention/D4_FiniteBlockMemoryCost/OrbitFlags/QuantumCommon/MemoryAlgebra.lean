import CatalystCenterPetz.FixedPointCommutant
import CatalystCenterPetz.StarAlgebraBlockDecomp

/-! A faithful invariant state makes the generated unital star algebra
of fixed observables pointwise fixed by the dual channel. -/
namespace QuantumCommon
open CatalystCenterPetz

theorem dual_fixed_algebra {d : ℕ} {τ : Type} (U : CPTPMap d d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hp : IsPD P) (hf : U.apply P = P)
    (G : τ → Matrix (Fin d) (Fin d) ℂ) (hg : ∀ i, U.dualApply (G i) = G i)
    {Z : Matrix (Fin d) (Fin d) ℂ} (hz : Z ∈ starGenSet G) : U.dualApply Z = Z := by
  change StarGen G Z at hz
  induction hz with
  | gen i => exact hg i
  | zero => exact U.dualApply_zero
  | one => exact U.dualApply_one
  | add _ _ hx hy => rw [U.dualApply_add,hx,hy]
  | sub _ _ hx hy => rw [U.dualApply_sub,hx,hy]
  | smul c _ hx => rw [U.dualApply_smul,hx]
  | mul _ _ hx hy => exact (heisenberg_fixed_mul_and_star U hp hf hx hy).1
  | star _ hx => exact (heisenberg_fixed_mul_and_star U hp hf hx hx).2

end QuantumCommon
