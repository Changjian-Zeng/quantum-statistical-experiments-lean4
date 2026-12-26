import QuantumCommon.AtSing
import QuantumCommon.AtForwardSchatten
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {M : Sq I} {s x : ℝ}

theorem atMoment_band (hm : M ≠ 0)
    (hb : ∀ {n : ℕ} {D : Type} [Fintype D] [Nonempty D]
      {v : D → ℝ} {E : D → Sq (Fin n → I)},
      AtSpectrum (tensorPowerMat M n * (tensorPowerMat M n)ᴴ) v E →
      (∀ i, n*x ≤ atSingCost (sqrt (v i)) (E i).trace.re s) ∧
      ∃ i, atSingCost (sqrt (v i)) (E i).trace.re s ≤ n*x + 2*log (Fintype.card D)) :
    AtEnvelope M s x := by
  intro n _
  obtain ⟨D,f,v,E,h⟩ := atAngle_spectrum (posSemidef_self_mul_conjTranspose (tensorPowerMat M n))
  obtain ⟨hne,hc⟩ := atMoment_card hm h
  refine ⟨D,f,hne,_,_,_,_,h.svd_slice,hc.trans ?_,
    fun i => atSingCost_exp (sqrt_pos.mpr (h.pos i)) (h.svd_pos i),hb h⟩
  exact Nat.le_self_pow (by decide) _

theorem atMoment_positive (hm : M ≠ 0) (hs : 0 < s) (hu : s ≤ 1) :
    AtEnvelope M s (-2*s*log (atMoment M s)) := by
  apply atMoment_band hm
  intro n D fi ne v E h
  exact atReturn_moment hs hu (atMoment_pos hm hs) (fun i => sqrt_pos.mpr (h.pos i))
    h.svd_pos (atMoment_sum hs h)

end QuantumCommon
