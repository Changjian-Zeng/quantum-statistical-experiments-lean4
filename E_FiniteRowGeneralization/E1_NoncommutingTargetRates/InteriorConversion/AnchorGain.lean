import DominatingRow
import PureBoundary

/-! Mix each target with a distinguished row that contains every target support. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology

/-- Applying a fixed channel to each approximating family preserves its
overhead and sends its limit to the prescribed new target. -/
theorem weak_postcompose {ι I J D : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
    {X : ι → Sq I} {Y : ι → Sq J} {B : ι → Sq D}
    (hw : WeakApprox X Y) (e : Exact Y B) : WeakApprox X B := by
  obtain ⟨Φ,hΦ⟩ := e
  let f (Z : ι → Sq J) (i : ι) := Φ.apply (Z i)
  have hc : Continuous f := continuous_pi fun i =>
    Φ.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply i)
  have ht : Tendsto f (𝓝 Y) (𝓝 B) := by
    rw [← show f Y = B from funext hΦ]
    exact hc.tendsto _
  apply ht.frequently
  apply hw.mono
  rintro Z ⟨hz,c,hc'⟩
  have h : Exact Z (f Z) := ⟨Φ,fun _ => rfl⟩
  exact ⟨fun i => Φ.apply_isQuantumState (hz i),
    c,fun n => exact_trans (hc' n) (exact_power h n)⟩

/-- The anchor becomes faithful on its own support. A strict gain and a
common-support return there both transport back to the original coordinates. -/
theorem weak_anchor_gain {h a b : ℕ} [Nonempty (Fin h)]
    {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) (j : Fin h)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (hw : WeakApprox X Y) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    StrictGain X (resetRows Y j t) ∧ CommonReturn X (resetRows Y j t) := by
  obtain ⟨d,B,yb,back,hb,_,hj⟩ := anchor_frame hy j hs
  have g : StrictGain X (resetRows B j t) :=
    (weak_approx_iff_mix hx hb hj).mp (weak_postcompose hw yb) t ht
  have r := strict_common_return hx (mixedRows_faithful hb hj ht) g
  have e := reset_transport back j t
  refine ⟨?_,common_return_push (exact_id X) e r⟩
  obtain ⟨n,m,hn,hm,p⟩ := g
  exact ⟨n,m,hn,hm,exact_trans p (exact_power e m)⟩

end QuantumCommon
