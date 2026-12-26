import QuantumCommon.GapReadout
import QuantumCommon.GapUniformPair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ}
    {D : J → Matrix (Fin n → E) (Fin n → E) ℂ}

theorem gap_decay {i j : E} {δ : ℝ}
    (hd : ∀ j, (D j).PosSemidef) (hs : ∑ j, D j = 1)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1)
    (hij : i ≠ j) (hd' : 0 ≤ δ) (hi : δ ≤ w i) (hj : δ ≤ w j) (z : E → ℝ) (t : ℝ) :
    ∑ r, ‖probeChar (readWord w v D) (gapWordSlope z) t r‖ ≤
      exp (-(n : ℝ) * (δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4 *
        ‖gapPhase (t*z i) - gapPhase (t*z j)‖ ^ 2)) := by
  let a := fun i => gapPhase (t * z i)
  have ha : ∀ i, ‖a i‖ = 1 := fun i => phase_norm _
  obtain ⟨x,y,p,hp,he,hx,hy⟩ := gap_split hw ht hv ha hij hd' hi hj
  have hl := gap_read_power n D hd hs x y p hp he hx hy
  change ∑ r, ‖(D r * tensorPowerMat (phaseMatrix v w z t) n).trace‖ ≤ _ at hl
  simp_rw [phase_trace z t hd] at hl
  refine hl.trans ?_
  let c := δ * (‖star (v i) ⬝ᵥ v j‖ ^ 2 * ‖a i - a j‖ ^ 2 / 4)
  have h0 : 0 ≤ 1 - c := by
    rw [show 1 - c = _ from hx.symm]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (by positivity)
  have h1 : 1 - c ≤ exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  apply (pow_le_pow_left₀ h0 h1 n).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [c,a]
  ring

end QuantumCommon
