import QuantumSpectral.TraceMoment
import QuantumSpectral.CompactRate
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! Continuity of positive spectral powers, including at support changes. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

variable {m : ℕ} {S T : Set (Space m)}

theorem spectral_power_continuous {t : ℝ} (ht : 0 < t) (hs : ∀ X ∈ S, X.PosSemidef) :
    ContinuousOn (fun X => matPosRpow X t) S := by
  let p : ℝ≥0 := ⟨t,ht.le⟩
  have hp : 0 < p := ht
  have gc : ContinuousOn (fun X : Space m => X ^ p) S :=
    (CFC.continuousOn_nnrpow p).mono (fun X hX => (hs X hX).nonneg)
  refine gc.congr fun X hX => ?_
  have hx := hs X hX
  change matPosRpow X t = X ^ p
  rw [CFC.nnrpow_eq_rpow hp,CFC.rpow_eq_cfc_real hx.nonneg,hx.isHermitian.cfc_eq]
  unfold matPosRpow
  rw [dite_eq_left hx.isHermitian,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  apply congrArg (fun a : Fin m → ℂ =>
    (hx.isHermitian.eigenvectorUnitary : Space m) * diagonal a *
      (hx.isHermitian.eigenvectorUnitary : Space m)ᴴ)
  funext i
  change ((if 0 < hx.isHermitian.eigenvalues i then (hx.isHermitian.eigenvalues i) ^ t
      else 0 : ℝ) : ℂ) = ((hx.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)
  rcases (hx.eigenvalues_nonneg i).eq_or_lt with e|e
  · simp [← e,Real.zero_rpow ht.ne']
  · simp [e]


theorem pair_moment_continuous (hs : ∀ X ∈ S, X.PosSemidef) (ht : ∀ Y ∈ T, Y.PosSemidef)
    (d r : ℝ) {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun p : Space m × Space m => Real.exp (t*d+(1-t)*r) *
      (matPosRpow p.1 t * matPosRpow p.2 (1-t)).trace.re) (S ×ˢ T) := by
  have hx := (spectral_power_continuous h.1 hs).comp' continuous_fst.continuousOn
    (show MapsTo Prod.fst (S ×ˢ T) S from fun _ hx => hx.1)
  have hy := (spectral_power_continuous (sub_pos.mpr h.2) ht).comp' continuous_snd.continuousOn
    (show MapsTo Prod.snd (S ×ˢ T) T from fun _ hy => hy.2)
  have tr : Continuous (fun A : Space m => A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hxy : ContinuousOn (fun p : Space m × Space m =>
      matPosRpow p.1 t * matPosRpow p.2 (1-t)) (S ×ˢ T) := by
    apply ContinuousOn.mul
    · exact hx
    · exact hy
  apply ContinuousOn.mul continuousOn_const
  exact tr.comp_continuousOn hxy

end QuantumSpectral

#print axioms QuantumSpectral.spectral_power_continuous
#print axioms QuantumSpectral.pair_moment_continuous
