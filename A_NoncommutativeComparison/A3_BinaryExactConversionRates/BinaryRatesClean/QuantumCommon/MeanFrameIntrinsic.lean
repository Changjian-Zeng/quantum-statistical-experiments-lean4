import QuantumCommon.MeanFrameActive

/-! For simple spectra, the sum of normalized column projectors is a
matrix associated with the input pair itself. The specific frame, the
ordering of columns, and their nonzero scalings do not affect it. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1450000
variable {I : Type} [Fintype I] [DecidableEq I]
    {V W : Sq I} {a b c d : I → ℝ}

theorem frame_labels_intrinsic (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j)))
    (ea : pairField V a = pairField W c) (eb : pairField V b = pairField W d) :
    ∃ e : I ≃ I, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      framePure V i = framePure W (e i) := by
  have h := frame_active_iff (CPTPMap.id I) hv hw ha hb hc hd hx hy hu hz
    (s := 1/2) (by constructor <;> norm_num)
  simpa using h.mp ⟨by simpa using ea,by simpa using eb,by rw [ea,eb]⟩

theorem frame_sum_intrinsic (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hx : ∀ i, 0 < a i+b i) (hy : ∀ j, 0 < c j+d j)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j)))
    (ea : pairField V a = pairField W c) (eb : pairField V b = pairField W d) :
    ∑ i, framePure V i = ∑ j, framePure W j := by
  obtain ⟨e,he⟩ := frame_labels_intrinsic hv hw ha hb hc hd hx hy hu hz ea eb
  exact Fintype.sum_equiv e _ _ (fun i => (he i).2.2)

end QuantumCommon
