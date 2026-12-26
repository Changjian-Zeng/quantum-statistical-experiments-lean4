import QuantumCommon.ArcRate

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

theorem arc_energy_self (p : ℝ) : arcEnergy p p 0=0 := by
  unfold arcEnergy spinDiv
  have hz (x : ℝ) : x * log (x/x) = 0 := by
    by_cases h : x=0
    · simp [h]
    rw [div_self h, log_one,mul_zero]
  rw [hz,hz]
  ring

theorem arc_balance {p q c s : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1) :
    ∃ u : ℝ, 0 < u ∧ u < s ∧
      arcEnergy p (arcSite p q c s u) u =
        arcEnergy q (arcSite p q c s u) (arcOpp c s u) := by
  let r := arcSite p q c s
  have hr : ContinuousOn r (Set.Icc 0 s) := by
    change ContinuousOn (fun u => 1 / (1 + exp (arcRate p q c s u))) _
    refine continuousOn_const.div (continuousOn_const.add (Real.continuous_exp.comp_continuousOn ?_)) ?_
    swap
    · intro u _
      change 1 + exp (arcRate p q c s u) ≠ 0
      positivity
    have hd : ContinuousOn (arcDen p q c s) (Set.Icc 0 s) := by unfold arcDen arcOpp arcAlong; fun_prop
    exact continuousOn_const.div hd
      (fun u hu => (arc_den hp hp' hq hq' hc hs h hu.1 hu.2).ne')
  have hd (a : ℝ) (ha : 0 < a) (ha' : a < 1/2) :
      ContinuousOn (fun u => spinDiv (r u) a) (Set.Icc 0 s) := by
    have hn : ∀ u ∈ Set.Icc (0:ℝ) s, 0 < r u ∧ r u < 1/2 := by
      intro u hu
      obtain ⟨h₁,h₂,_⟩ := arc_site hp hp' hq hq' hc hs h hu.1 hu.2
      exact ⟨h₁,h₂⟩
    exact (hr.mul ((hr.div_const a).log fun u hu => (div_pos (hn u hu).1 ha).ne')).add
      ((continuousOn_const.sub hr).mul (((continuousOn_const.sub hr).div_const (1-a)).log
        fun u hu => (div_pos (by change 0 < 1-r u; linarith [(hn u hu).2]) (by linarith)).ne'))
  let f := fun u => arcEnergy p (r u) u - arcEnergy q (r u) (arcOpp c s u)
  have hf : ContinuousOn f (Set.Icc 0 s) := by
    have h₁ := hd p hp hp'
    have h₂ := hd q hq hq'
    unfold f arcEnergy
    exact (h₁.add (by fun_prop)).sub (h₂.add (by unfold arcOpp; fun_prop))
  have hl : f 0 < 0 := by
    have h₀ : arcOpp c s 0=s := by simp [arcOpp]
    unfold f r
    rw [arc_zero hp hp' hq hq' hc hs, h₀,arc_energy_self]
    linarith [arc_energy_pos hp hp' hq hq' hs]
  have hh : 0 < f s := by
    obtain ⟨h₁,h₂⟩ := arc_end hp hp' hq hq' hc hs h
    unfold f r
    rw [h₁,h₂,arc_energy_self,sub_zero]
    exact arc_energy_pos hq hq' hp hp' hs
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hs.le hf (show (0:ℝ) ∈ Set.Icc (f 0) (f s)
    from ⟨hl.le,hh.le⟩)
  refine ⟨u,hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_,sub_eq_zero.mp he⟩
  · rintro rfl
    exact hl.ne he
  · rintro rfl
    exact hh.ne' he

end QuantumCommon
