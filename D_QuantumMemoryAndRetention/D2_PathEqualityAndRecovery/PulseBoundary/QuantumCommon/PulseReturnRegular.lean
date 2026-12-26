import QuantumCommon.PulseReturnStrip

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}

theorem pulse_strip_regular (h : PulseStrip H L Ω F X Y)
    (dF : HasDerivAt F ((2:ℂ)⁻¹ • (L-H)) 0) :
    X 0 = 1 ∧ Y 0 = 1 ∧ HasDerivAt X 0 0 ∧ HasDerivAt Y 0 0 ∧
    (∀ i j, AnalyticOnNhd ℝ (fun t => X t i j) Set.univ) ∧
    (∀ i j, AnalyticOnNhd ℝ (fun t => Y t i j) Set.univ) := by
  have h₀ : (X 0,Y 0) = (1 : PulseSpace ι κ) := by
    simpa only [pulse_rotation_zero,Complex.ofReal_zero,zero_mul,h.origin,mul_one] using h.samples 0
  have hd := pulse_strip_tangent h dF
  have ha := pulse_strip_samples h
  let U := ContinuousLinearMap.fst ℝ (Matrix ι ι ℂ) (Matrix κ κ ℂ)
  let V := ContinuousLinearMap.snd ℝ (Matrix ι ι ℂ) (Matrix κ κ ℂ)
  refine ⟨congrArg Prod.fst h₀,congrArg Prod.snd h₀,
    U.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd,V.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd,?_,?_⟩
  · intro i j t ht
    let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact ((E.comp U).analyticAt _).comp (ha t ht)
  · intro i j t ht
    let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact ((E.comp V).analyticAt _).comp (ha t ht)

end QuantumCommon
