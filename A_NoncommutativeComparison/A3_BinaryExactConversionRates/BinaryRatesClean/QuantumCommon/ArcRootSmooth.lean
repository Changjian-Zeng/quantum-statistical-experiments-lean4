import QuantumCommon.ArcRootPair
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth dependence of powers on two distinct eigenvalues.
The expression for the matrix uses no parameter-dependent choice of basis. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {z : E} {M : E → Sq (Fin 2)} {p : E → ℝ}

private theorem arcRoot_det (hm : ContDiffAt ℝ n M z) :
    ContDiffAt ℝ n (fun x => (M x).det.re) z := by
  have he (i j : Fin 2) : ContDiffAt ℝ n (fun x => M x i j) z :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp z hm
  simp only [det_fin_two]
  exact Complex.reCLM.contDiff.contDiffAt.comp z
    (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0)))

private theorem arcRoot_sum (hm : ContDiffAt ℝ n M z) :
    ContDiffAt ℝ n (fun x => arcRootSum (M x)) z :=
  (contDiffAt_const.add (arcRoot_det hm)).sub
    (arcRoot_det (hm.sub (contDiffAt_const (c := 1))))

theorem arcRoot_disc (hm : ContDiffAt ℝ n M z) :
    ContDiffAt ℝ n (fun x => arcRootDisc (M x)) z :=
  ((arcRoot_sum hm).pow 2).sub (contDiffAt_const.mul (arcRoot_det hm))

private theorem arcRoot_ofReal (hp : ContDiffAt ℝ n p z) :
    ContDiffAt ℝ n (fun x => (p x : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hp

theorem arcRoot_spectral (hm : ContDiffAt ℝ n M z) (hp : ContDiffAt ℝ n p z)
    (hpos : ∀ x, (M x).PosDef) (hd : 0 < arcRootDisc (M z)) :
    ContDiffAt ℝ n (fun x => mpow (M x) (p x)) z := by
  let a := fun x => arcRootLo (M x)
  let b := fun x => arcRootHi (M x)
  have hs := arcRoot_sum hm
  have hδ := arcRoot_disc hm
  have hq := hδ.sqrt hd.ne'
  have ha : ContDiffAt ℝ n a z := (hs.sub hq).div contDiffAt_const (by norm_num)
  have hb : ContDiffAt ℝ n b z := (hs.add hq).div contDiffAt_const (by norm_num)
  obtain ⟨h₁,h₂,_,_⟩ := arcRoot_pair_values (hpos z)
  have hg : b z - a z ≠ 0 := (sub_pos.mpr (arcRoot_lt hd)).ne'
  let u := fun x => Real.exp (p x * Real.log (a x))
  let v := fun x => Real.exp (p x * Real.log (b x))
  let β := fun x => (v x - u x) / (b x - a x)
  let α := fun x => u x - β x * a x
  have hu : ContDiffAt ℝ n u z := (hp.mul (ha.log h₁.ne')).exp
  have hv : ContDiffAt ℝ n v z := (hp.mul (hb.log h₂.ne')).exp
  have hβ : ContDiffAt ℝ n β z := (hv.sub hu).div (hb.sub ha) hg
  have hα : ContDiffAt ℝ n α z := hu.sub (hβ.mul ha)
  have hf : ContDiffAt ℝ n (fun x => (α x:ℂ) • (1 : Sq (Fin 2)) + (β x:ℂ) • M x) z :=
    ((arcRoot_ofReal hα).smul contDiffAt_const).add ((arcRoot_ofReal hβ).smul hm)
  apply hf.congr_of_eventuallyEq
  have hnear : ∀ᶠ x in 𝓝 z, 0 < arcRootDisc (M x) :=
    continuousAt_const.eventually_lt hδ.continuousAt hd
  filter_upwards [hnear] with x hx
  obtain ⟨_,_,he,hf'⟩ := arcRoot_pair_values (hpos x)
  exact Consumer.pencilFormula PosDef.one (hpos x) (arcRoot_lt hx).ne he hf'
    (hasMean_from_one (hpos x) (p x))

end QuantumCommon
