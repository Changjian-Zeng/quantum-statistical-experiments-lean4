import QuantumSpectral.InnerMoment
import QuantumSpectral.SplitTestWeighted

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

theorem uniform_tensor_moment (pb : B.PosSemidef) (dom : M ∈ bareRegion (flatStates d ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∀ n : ℕ,
      (matPosRpow (tilt B M h) (1 / (1-h))).trace.re ^ n ≤
        ((n:ℝ)+1) ^ ((d:ℝ) * (1/(1-h))) := by
  obtain ⟨h,hi,meas⟩ := all_tensor_measurements pb dom ht off
  refine ⟨h,hi,?_⟩
  intro n
  let p := 1 / (1-h)
  have hp : 0 < p := one_div_pos.mpr (sub_pos.mpr hi.2)
  rw [← moment_tensor (tilt_psd pb dom.1 h) p n,← tilt_tensor pb dom.1 h n]
  have pbn := tensor_positive pb n
  have pmn := tensor_positive dom.1 n
  obtain ⟨G⟩ := tensor_splitting pb n
  obtain ⟨U,hu,eq⟩ := moment_basis (tilt_psd pbn pmn h) hp
  have e := meas n _ (splitTest G U) (split_pos G U) (split_sum G hu)
  have s := split_weighted_table G pbn pmn hu hi e.2
  rw [← eq,Real.rpow_natCast_mul (show (0:ℝ) ≤ n+1 by positivity)]
  simp only [basis_read,spectral_group_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at s
  exact s

theorem inner_moment_weighted (pb : B.PosSemidef) (dom : M ∈ bareRegion (flatStates d ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, (matPosRpow (tilt B M h) (1 / (1-h))).trace.re ≤ 1 := by
  obtain ⟨h,hi,bound⟩ := uniform_tensor_moment pb dom ht off
  exact ⟨h,hi,tensor_polynomial_remove bound⟩

end QuantumSpectral
