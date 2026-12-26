import QuantumCommon.GapBandRead
import QuantumCommon.GapFilterBand
import QuantumCommon.GapNear

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

theorem gap_resolve {I J : Type} [Fintype I] [Fintype J]
    {p : J → I → ℝ} {x : I → ℝ} {H u b : ℝ} {m : ℕ}
    (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k)
    (hp : ∀ j i, 0 ≤ p j i) (hs : ∑ j, ∑ i, p j i = 1)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hw : (2 : ℝ)^k * u * H ≤ 1 / 64)
    (hm : 0 < m)
    (ht : (2:ℝ)^((2*k+4)*m) * (∑ j,∑ i ∈ missed H x (fun _ => C j),p j i) ≤ 1/8)
    (hd : ∀ a : ℕ, m ≤ a → a ≤ 2*m*k → ∑ j, ‖probeChar p x ((a:ℝ) * u) j‖ ≤ exp (-b)) :
    1/4 ≤ (2:ℝ)^((2*k+4)*m) * ((2*m*k+1:ℕ):ℝ) * exp (-b) := by
  let f := fun j y => gapMajor m (gapResidual u (C j) y)
  have hf (j) : freqBand u m (2*m*k) ((2:ℝ)^((2*k+4)*m)) (f j) :=
    gap_filter_band u (C j) (hc j) hm
  have hg (j y) (h : ∃ z ∈ C j, |y-z| < H) : ‖1 - f j y‖ ≤ 1/2 :=
    gap_major hm (gap_residual hu hH (hc j) hw h)
  have hA : 1 ≤ (2:ℝ)^((2*k+4)*m) := one_le_pow₀ (by norm_num)
  exact (gap_near C hp hs f (fun j => (hf j).bound) hg hA ht).trans
    (gap_band_read hf (by positivity) (exp_pos _).le hd)

end QuantumCommon
