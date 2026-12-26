import QuantumSpectral.PowerLoss
import QuantumSpectral.GroupsProjection
import QuantumSpectral.SplitTest
import QuantumSpectral.TensorMoment

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {J : Type} [Fintype J] [Nonempty J]

theorem row_power_bound (pb : B.PosSemidef) (pm : M.PosSemidef) (G : Splitting B J)
    (hh : 0 < h) (hp : 0 < p) {U : Space d} (hu : U * Uᴴ = 1)
    (zero : ∀ a, expectation B (splitTest G U a) = 0 → expectation M (splitTest G U a) = 0)
    (cap : ∑ a, (expectation M (splitTest G U a) /
      (expectation B (splitTest G U a)) ^ h) ^ p ≤ 1) :
    ∑ i, ((Uᴴ * tilt B M h * U) i i).re ^ p ≤ ((Fintype.card J : ℝ)^2) ^ p := by
  have pt := tilt_psd pb pm h
  simp only [← basis_read]
  apply split_table_estimate hp _ (fun i => expectation_positive pt
    (show (basisTest U i).PosSemidef from posSemidef_vecMulVec_self_star _))
    (fun a => expectation (tilt B M h) (splitTest G U a))
    (fun a => expectation_positive pt (split_pos G U a)) (split_cost G pt U)
  refine le_trans (Finset.sum_le_sum ?_) cap
  rintro ⟨i,j⟩ _
  apply Real.rpow_le_rpow (expectation_positive pt (split_pos G U _)) _ hp.le
  rw [split_tilt G pb M U hh i j]
  exact split_div_le (expectation_positive pm (split_pos G U _))
    (expectation_positive pb (split_pos G U _)) (split_upper G hu i j) (zero _) hh

theorem inner_moment (pb : B.PosSemidef) (dom : M ∈ bareRegion (flatStates d ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, (matPosRpow (tilt B M h) (1 / (1-h))).trace.re ≤ 1 := by
  obtain ⟨h,hi,meas⟩ := all_tensor_measurements pb dom ht off
  refine ⟨h,hi,?_⟩
  let p := 1 / (1-h)
  have hp : 0 < p := one_div_pos.mpr (sub_pos.mpr hi.2)
  have pt := tilt_psd pb dom.1 h
  apply histogram_remove d p
  intro n
  rw [← moment_tensor pt p n,← tilt_tensor pb dom.1 h n]
  have pbn := tensor_positive pb n
  have pmn := tensor_positive dom.1 n
  obtain ⟨G⟩ := tensor_splitting pb n
  obtain ⟨U,hu,eq⟩ := moment_basis (tilt_psd pbn pmn h) hp
  rw [← eq]
  have readout := meas n _ (splitTest G U) (split_pos G U) (split_sum G hu)
  exact row_power_bound pbn pmn G hi.1 hp hu readout.1 readout.2

end QuantumSpectral
