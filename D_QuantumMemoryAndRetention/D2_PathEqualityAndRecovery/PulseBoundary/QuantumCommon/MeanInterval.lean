import QuantumCommon.MeanTrace
import QuantumCommon.MaskChannel

/-! Closed midpoint propagation, including the two shorted endpoints. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B V M : Sq I} {a b : I → ℝ} {s t : ℝ}

theorem mean_interval {P : ℝ → Prop} (h : IsClosed {s | P s})
    (hl : P 0) (hr : P 1) (hm : ∀ u v, P u → P v → P ((u+v)/2))
    (hs : s ∈ Set.Icc (0:ℝ) 1) : P s := by
  obtain ⟨u,⟨huu,hu⟩,hU⟩ := (isCompact_Icc.inter_right h).exists_isGreatest
    (show (Set.Icc 0 s ∩ {s | P s}).Nonempty from ⟨0,⟨le_rfl,hs.1⟩,hl⟩)
  obtain ⟨v,⟨hvv,hv⟩,hV⟩ := (isCompact_Icc.inter_right h).exists_isLeast
    (show (Set.Icc s 1 ∩ {s | P s}).Nonempty from ⟨1,⟨hs.2,le_rfl⟩,hr⟩)
  have hu' : u ∈ Set.Icc (0:ℝ) s := by assumption
  have hv' : v ∈ Set.Icc s (1:ℝ) := by assumption
  have hab := hm u v hu hv
  have hh : v ≤ u := by
    rcases le_total ((u+v)/2) s with he|he
    · have := hU (show (u+v)/2 ∈ Set.Icc 0 s ∩ {s | P s}
        from ⟨⟨by linarith [hu'.1,hs.1,hv'.1],he⟩,hab⟩)
      linarith
    · have := hV (show (u+v)/2 ∈ Set.Icc s 1 ∩ {s | P s}
        from ⟨⟨he,by linarith [hv'.2,hs.2,hu'.2]⟩,hab⟩)
      linarith
  rwa [← le_antisymm hu'.2 (hv'.1.trans hh)]

theorem operatorPath_continuous (V : Sq I) (a b : I → ℝ) :
    Continuous (operatorPath V a b) := by
  have he (i : I) : Continuous (fun t => edgeSeg (a i) (b i) t) := by
    unfold edgeSeg
    split <;> fun_prop
  unfold operatorPath pairField
  refine Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
  apply continuous_matrix
  intro i j
  simp only [diagonal_apply]
  split <;> fun_prop

theorem operatorPath_start (V : Sq I) (ha : ∀ i, 0 ≤ a i) (b : I → ℝ) :
    operatorPath V a b 0 = shortBlock V a b := by
  unfold operatorPath pairField shortBlock
  congr 3
  funext i
  by_cases h : 0 < b i
  · rcases (ha i).eq_or_lt with e|e
    · simp [edgeSeg,← e]
    · simp [edgeSeg,h,e]
  · simp [edgeSeg,h]

theorem operatorPath_end (V : Sq I) (a : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    operatorPath V a b 1 = shortBlock V b a := by
  unfold operatorPath pairField shortBlock
  congr 3
  funext i
  by_cases h : 0 < a i
  · rcases (hb i).eq_or_lt with e|e
    · simp [edgeSeg,← e]
    · simp [edgeSeg,h,e,Real.exp_log (div_pos e h),mul_div_cancel₀ _ h.ne']
  · simp [edgeSeg,h]

theorem mean_path_mid (V : Sq I) (a b : I → ℝ) (s t : ℝ) :
    operatorPath V (fun i => edgeSeg (a i) (b i) s) (fun i => edgeSeg (a i) (b i) t) (1/2) =
      operatorPath V a b ((s+t)/2) := by
  unfold operatorPath
  congr 1
  funext i
  by_cases h : 0 < a i ∧ 0 < b i
  · let l := log (b i/a i)
    have hpos (u : ℝ) : 0 < a i * exp (u*l) := mul_pos h.1 (exp_pos _)
    simp only [edgeSeg,ite_eq_left h]
    rw [ite_eq_left (And.intro (hpos s) (hpos t))]
    rw [mul_div_mul_left _ _ h.1.ne',← Real.exp_sub,Real.log_exp,mul_assoc,← Real.exp_add]
    congr 2
    ring
  · simp [edgeSeg,h]
end QuantumCommon
