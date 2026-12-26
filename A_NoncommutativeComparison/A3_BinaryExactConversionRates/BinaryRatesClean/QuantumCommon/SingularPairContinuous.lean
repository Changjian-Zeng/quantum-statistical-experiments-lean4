import QuantumCommon.SingularPairContinuousBase

/-! Continuity after minimizing over a compact order interval. At a
missing atom the endpoint convention is lower semicontinuous. For an
upper bound, an interior order approximates any witness and at such an
order both positive-part powers are continuous even at a zero mass. -/
noncomputable section
namespace QuantumCommon
open Real Filter Set Topology
set_option maxHeartbeats 1500000

private theorem bern_edge_nn (x y s : ℝ) : 0 ≤ edgeSeg x y s := by
  unfold edgeSeg
  split
  · rename_i h
    exact mul_nonneg h.1.le (exp_pos _).le
  · exact le_rfl

private theorem bern_edge_lower {X : Type} [TopologicalSpace X] {u v s : X → ℝ}
    {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t) {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hs : ContinuousAt s x) :
    LowerSemicontinuousAt (fun y => w (s y) * edgeSeg (u y) (v y) (s y)) x := by
  intro a ha
  change a < w (s x) * edgeSeg (u x) (v x) (s x) at ha
  by_cases h : 0 < u x ∧ 0 < v x
  · have hf : ContinuousAt
        (fun y => w (s y) * (u y * exp (s y * log (v y / u y)))) x :=
      (hw.continuousAt.comp hs).mul (hu.mul (hs.mul
        ((hv.div hu h.1.ne').log (div_pos h.2 h.1).ne')).rexp)
    rw [edgeSeg, ite_eq_left h] at ha
    filter_upwards [continuousAt_const.eventually_lt hf ha,
      continuousAt_const.eventually_lt hu h.1, continuousAt_const.eventually_lt hv h.2]
      with y hy h₁ h₂
    simpa only [edgeSeg,ite_eq_left (And.intro h₁ h₂)] using hy
  · rw [edgeSeg,ite_eq_right h,mul_zero] at ha
    exact Eventually.of_forall fun y => ha.trans_le
      (mul_nonneg (hn (s y)) (bern_edge_nn (u y) (v y) (s y)))

private def bernVal (w : ℝ → ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  w s * (edgeSeg p.1 p.2 s + edgeSeg (1-p.1) (1-p.2) s)

private theorem bern_val_lower {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t) :
    LowerSemicontinuous (fun z : (ℝ × ℝ) × ℝ => bernVal w z.1 z.2) := by
  simp only [bernVal,mul_add]
  intro z
  have h₁ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => z.1.1) z := continuous_fst.fst.continuousAt
  have h₂ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => z.1.2) z := continuous_fst.snd.continuousAt
  exact (bern_edge_lower hw hn h₁ h₂ continuousAt_snd).add
    (bern_edge_lower hw hn (continuousAt_const.sub h₁) (continuousAt_const.sub h₂) continuousAt_snd)

private theorem bern_bdd {w : ℝ → ℝ} (hn : ∀ s, 0 ≤ w s) (p : ℝ × ℝ) :
    BddBelow (bernVal w p '' Icc 0 1) := by
  refine ⟨0,?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact mul_nonneg (hn s) (add_nonneg (bern_edge_nn _ _ _) (bern_edge_nn _ _ _))

private theorem bern_nonempty (w : ℝ → ℝ) (p : ℝ × ℝ) :
    (bernVal w p '' Icc 0 1).Nonempty :=
  ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩

private theorem bern_lower {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t)
    (p : ℝ × ℝ) (a : ℝ) (ha : a < bernMinimum w p) :
    ∀ᶠ q in 𝓝 p, a < bernMinimum w q := by
  obtain ⟨b,hab,hb⟩ := exists_between ha
  let N := {z : (ℝ × ℝ) × ℝ | b < bernVal w z.1 z.2}
  have ho : IsOpen N :=
    lowerSemicontinuous_iff_isOpen_preimage.mp (bern_val_lower hw hn) b
  have hi : ({p} : Set (ℝ × ℝ)) ×ˢ Icc (0:ℝ) 1 ⊆ N := by
    rintro ⟨q,s⟩ ⟨hq,hs⟩
    change q = p at hq
    subst q
    exact hb.trans_le (csInf_le (bern_bdd hn p) ⟨s,hs,rfl⟩)
  obtain ⟨U,V,hU,_,hp,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  filter_upwards [hU.mem_nhds (hp (mem_singleton p))] with q hq
  apply hab.trans_le
  apply le_csInf (bern_nonempty w q)
  rintro _ ⟨s,hs,rfl⟩
  exact (show b < bernVal w q s from hUV (show (q,s) ∈ U ×ˢ V from ⟨hq,hV hs⟩)).le

private theorem bern_edge_interior (x y : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    edgeSeg x y s = (max x 0) ^ (1-s) * (max y 0) ^ s := by
  rcases le_or_gt x 0 with hx|hx
  · rw [max_eq_right hx, Real.zero_rpow (sub_pos.mpr hs.2).ne',zero_mul,
      edgeSeg,ite_eq_right (fun h => hx.not_gt h.1)]
  rcases le_or_gt y 0 with hy|hy
  · rw [max_eq_right hy, Real.zero_rpow hs.1.ne',mul_zero,
      edgeSeg,ite_eq_right (fun h => hy.not_gt h.2)]
  rw [max_eq_left hx.le, max_eq_left hy.le, edgeSeg, ite_eq_left (And.intro hx hy),
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add, Real.log_div hy.ne' hx.ne',
    show log x * (1-s) + log y * s = log x + s*(log y-log x) by ring,
    Real.exp_add,Real.exp_log hx]

private theorem bern_fixed {w : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Continuous (fun p : ℝ × ℝ => bernVal w p s) := by
  simp only [bernVal,bern_edge_interior _ _ hs]
  have h {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun p => (max (u p) 0) ^ (1-s) * (max (v p) 0) ^ s) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ((hu.max continuous_const).continuousAt.rpow_const (Or.inr (sub_nonneg.mpr hs.2.le))).mul
      ((hv.max continuous_const).continuousAt.rpow_const (Or.inr hs.1.le))
  exact continuous_const.mul ((h continuous_fst continuous_snd).add
    (h (continuous_const.sub continuous_fst) (continuous_const.sub continuous_snd)))

private theorem bern_order {w : ℝ → ℝ} (hw : Continuous w) (p : ℝ × ℝ) :
    Continuous (bernVal w p) := by
  have hc (a b : ℝ) : Continuous (edgeSeg a b) := by
    by_cases h : 0 < a ∧ 0 < b
    · unfold edgeSeg
      simp only [ite_eq_left h]
      exact continuous_const.mul (continuous_id.mul continuous_const).rexp
    · simp only [show edgeSeg a b = fun _ : ℝ => (0:ℝ) from funext
        (fun _ => ite_eq_right h)]
      exact continuous_const
  exact hw.mul ((hc p.1 p.2).add (hc (1-p.1) (1-p.2)))

private theorem bern_upper {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t)
    (p : ℝ × ℝ) (a : ℝ) (ha : bernMinimum w p < a) :
    ∀ᶠ q in 𝓝 p, bernMinimum w q < a := by
  obtain ⟨_,⟨s,hs,rfl⟩,hs'⟩ := exists_lt_of_csInf_lt (bern_nonempty w p) ha
  have hc : s ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hs
  have hn' : {t | bernVal w p t < a} ∈ 𝓝 s :=
    (isOpen_lt (bern_order hw p) continuous_const).mem_nhds hs'
  obtain ⟨t,ht,hint⟩ := mem_closure_iff_nhds.mp hc _ hn'
  have hfix : Continuous (fun q => bernVal w q t) := bern_fixed hint
  filter_upwards [(isOpen_lt hfix continuous_const).mem_nhds
    (show bernVal w p t < a from ht)] with q hq
  exact (csInf_le (bern_bdd hn q) ⟨t,⟨hint.1.le,hint.2.le⟩,rfl⟩).trans_lt hq

theorem bern_continuous_global {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ s, 0 ≤ w s) :
    Continuous (bernMinimum w) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_order.mpr ⟨bern_lower hw hn p,bern_upper hw hn p⟩

theorem bern_continuous {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ s, 0 ≤ w s) :
    ContinuousOn (bernMinimum w) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
  (bern_continuous_global hw hn).continuousOn

end QuantumCommon
