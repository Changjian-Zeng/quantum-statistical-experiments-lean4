import QuantumCommon.MeanFrameBack
import QuantumCommon.MeanRestore

/-! Recovery on the original pair is decided by a single quadratic
moment of the normalized column projectors. No orthogonality of the
columns, or common dimension in advance, is assumed. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1700000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frame_restore_criteria (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ea : T.apply (pairField V a) = pairField W c) (eb : T.apply (pairField V b) = pairField W d)
    (es : commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s) :
    ∃ e : I ≃ J, (∀ i, T.apply (framePure V i) = framePure W (e i)) ∧
      (Exact (binaryRows (pairField W c) (pairField W d)) (binaryRows (pairField V a) (pairField V b)) ↔
        ∀ i j, (framePure V i * framePure V j).trace = (framePure W (e i) * framePure W (e j)).trace) ∧
      (Exact (binaryRows (pairField W c) (pairField W d)) (binaryRows (pairField V a) (pairField V b)) ↔
        ((∑ i, framePure V i)^2).trace = ((∑ j, framePure W j)^2).trace) := by
  obtain ⟨e,he⟩ := (frame_active_iff T hv hw ha hb hc hd hx hy hu hz hs).mp ⟨ea,eb,es⟩
  let P := framePure V
  let Q := fun i => framePure W (e i)
  have hP : ∀ i, (P i).PosSemidef := fun i => (framePure_state hv i).1
  have hQ : ∀ i, (Q i).PosSemidef := fun i => (framePure_state hw (e i)).1
  have eP : ∀ i, P i * P i = P i := framePure_idem hv
  have eQ : ∀ i, Q i * Q i = Q i := fun i => framePure_idem hw (e i)
  have hT : ∀ i, T.apply (P i) = Q i := fun i => (he i).2.2
  have hV : (∑ i, P i).PosDef := framePure_sum_posDef hv
  have eW : ∑ i, Q i = ∑ j, framePure W j := e.sum_comp (framePure W)
  have hW : (∑ i, Q i).PosDef := by rw [eW]; exact framePure_sum_posDef hw
  have g := frame_reverse_exact_iff hv hw ha hb hc hd hx hy hu hz hs es e
    (fun i => ⟨(he i).1,(he i).2.1⟩)
  refine ⟨e,hT,g.trans (mean_projection_iff T hP hQ eP eQ hV hW hT),?_⟩
  rw [← eW]
  exact g.trans (mean_projection_total_iff T hP hQ eP eQ hV hW hT)

theorem frame_restore_total_iff (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ea : T.apply (pairField V a) = pairField W c) (eb : T.apply (pairField V b) = pairField W d)
    (es : commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s) :
    Exact (binaryRows (pairField W c) (pairField W d)) (binaryRows (pairField V a) (pairField V b)) ↔
      ((∑ i, framePure V i)^2).trace = ((∑ j, framePure W j)^2).trace := by
  obtain ⟨_,_,_,h⟩ := frame_restore_criteria T hv hw ha hb hc hd hx hy hu hz hs ea eb es
  exact h

theorem frame_profile_le (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (ea : T.apply (pairField V a) = pairField W c) (eb : T.apply (pairField V b) = pairField W d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (pairField V a) (pairField V b) s ≤ commonProfile (pairField W c) (pairField W d) s := by
  have e : (operatorPath W c d s - T.apply (operatorPath V a b s)).PosSemidef :=
    path_data T.toLinearMap (fun _ h => T.apply_posSemidef h) ha hb hw hc hd ea eb hs
  have h := (Complex.nonneg_iff.mp e.trace_nonneg).1
  rw [trace_sub,T.apply_trace,Complex.sub_re,
    hasMean_trace ⟨W,c,d,hw,hc,hd,rfl,rfl,rfl⟩ hs,
    hasMean_trace ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ hs] at h
  exact sub_nonneg.mp h

theorem frame_restore_test (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ea : T.apply (pairField V a) = pairField W c) (eb : T.apply (pairField V b) = pairField W d) :
    Exact (binaryRows (pairField W c) (pairField W d)) (binaryRows (pairField V a) (pairField V b)) ↔
      commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s ∧
      ((∑ i, framePure V i)^2).trace = ((∑ j, framePure W j)^2).trace := by
  have h := frame_restore_total_iff T hv hw ha hb hc hd hx hy hu hz hs ea eb
  constructor
  · intro hR
    obtain ⟨U,hU⟩ := hR
    have hs' := Set.Ioo_subset_Icc_self hs
    have e := le_antisymm (frame_profile_le T hv hw ha hb hc hd ea eb hs')
      (frame_profile_le U hw hv hc hd ha hb (hU 0) (hU 1) hs')
    exact ⟨e,(h e).mp ⟨U,hU⟩⟩
  · rintro ⟨e,hr⟩
    exact (h e).mpr hr

end QuantumCommon
