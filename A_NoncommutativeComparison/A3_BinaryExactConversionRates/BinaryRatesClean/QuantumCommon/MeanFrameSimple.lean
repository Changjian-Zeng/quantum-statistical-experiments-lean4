import QuantumCommon.MeanFrameLabels
import QuantumCommon.MeanFrameAll

/-! Simple likelihood spectra reduce an equality-preserving binary
comparison to simultaneous conversion of normalized pure states. The
channel remains fixed throughout, and the trace weights are part of the
criterion. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1700000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frame_atoms_transfer (T : Sq I →ₗ[ℂ] Sq J) (hv : IsUnit V) (hw : IsUnit W)
    (e : I ≃ J) (he : ∀ i, a i * colMass V i = c (e i) * colMass W (e i))
    (hp : ∀ i, T (framePure V i) = framePure W (e i)) :
    T (pairField V a) = pairField W c := by
  rw [framePure_decompose hv,framePure_decompose hw,map_sum]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  rw [map_smul,he,hp]

theorem frame_edge_scale {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (s : ℝ) :
    edgeSeg x y s * u = edgeSeg (x*u) (y*u) s := by
  have e : edgeSeg u u s = u := by
    simp [edgeSeg,hu,hu.ne']
  simpa only [e] using edge_seg_mul hx hy hu.le hu.le s

theorem frame_positivetp_simple_iff (T : PositiveTP I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j)
    (hu : Function.Injective (fun i => b i/a i)) (hz : Function.Injective (fun j => d j/c j))
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    T.act (pairField V a) = pairField W c ∧ T.act (pairField V b) = pairField W d ∧
      commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s ↔
    ∃ e : I ≃ J, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      T.act (framePure V i) = framePure W (e i) := by
  have ha' : ∀ i, 0 ≤ a i := fun i => (ha i).le
  have hc' : ∀ j, 0 ≤ c j := fun j => (hc j).le
  constructor
  · rintro ⟨ea,eb,h⟩
    exact frame_simple_atoms T hv hw ha hb hc hd hu hz
      ((frame_profile_iff_sectors T hv hw ha' hb hc' hd ea eb hs).mp h)
  · rintro ⟨e,h⟩
    have hP := fun i => (h i).2.2
    have ea := frame_atoms_transfer T.act hv hw e (fun i => (h i).1) hP
    have eb := frame_atoms_transfer T.act hv hw e (fun i => (h i).2.1) hP
    refine ⟨ea,eb,(frame_profile_iff_sectors T hv hw ha' hb hc' hd ea eb hs).mpr ?_⟩
    apply (frame_sectors_iff T.positive hw ha' hb hc' hd).mpr
    refine ⟨ea,eb,?_⟩
    intro t
    unfold operatorPath
    refine frame_atoms_transfer T.act hv hw e ?_ hP
    intro i
    rw [frame_edge_scale (ha' i) (hb i) (colMass_pos hv i),
      frame_edge_scale (hc' (e i)) (hd (e i)) (colMass_pos hw (e i)),(h i).1,(h i).2.1]

theorem frame_simple_iff (T : CPTPMap I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j)
    (hu : Function.Injective (fun i => b i/a i)) (hz : Function.Injective (fun j => d j/c j))
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    T.apply (pairField V a) = pairField W c ∧ T.apply (pairField V b) = pairField W d ∧
      commonProfile (pairField V a) (pairField V b) s = commonProfile (pairField W c) (pairField W d) s ↔
    ∃ e : I ≃ J, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      T.apply (framePure V i) = framePure W (e i) :=
  frame_positivetp_simple_iff ⟨T.toLinearMap,fun _ h => T.apply_posSemidef h,T.apply_trace⟩
    hv hw ha hb hc hd hu hz hs

end QuantumCommon
