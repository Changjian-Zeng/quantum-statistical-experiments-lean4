import JointRational
import JointRepeat

noncomputable section
namespace LieMemory
open Matrix NormedSpace JointOrdered JointTransport JointAnchors JointInterior
open MeasureTheory Module Filter Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d f h : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    [NeZero d] [NeZero f]
    (W : Submodule ℝ (Pair (Fin d) (Fin f))) (C : Pair (Fin d) (Fin f))
    {U : Set W} {r : ℝ}

set_option maxHeartbeats 1400000 in
/-- Affine coordinates inside the common open image. The normalized pulse
integral in each coordinate is the corresponding basis vector. -/
theorem joint_patch_blocks (hc : C.1.IsHermitian ∧ C.2.IsHermitian)
    (hs : JointSelf W) (hb : ClosedBrackets W)
    (central : ∀ x : W, Commute C (x : Pair (Fin d) (Fin f))) (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
      r * Real.log (exp C.2 * exp x.val.2).trace.re)
    (H : W) (D : Fin h → W)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2)
    (tr : ∀ i, (X i).trace = 1) (diff : ∃ i j, X i ≠ X j) :
    ExchangeBlocks X Y r := by
  obtain ⟨i,hi⟩ := joint_nonconstant W C H D X hx tr diff
  obtain ⟨p,q,hp,hq,cop,lp,lq,hr⟩ := joint_rational W C hc hs hu hne hl (D i) hi
  rw [hr] at hl
  obtain ⟨z,hz⟩ := hne
  let k := finrank ℝ W
  let B := Module.finBasis ℝ W
  let E : (Fin k → ℝ) →L[ℝ] W := B.equivFun.symm.toLinearMap.toContinuousLinearMap
  let F (v : Fin k → ℝ) := z + E v
  let x (j : Fin k) := (j.val : ℝ)
  have ix : Function.Injective x := by
    intro j l e
    exact Fin.ext (Nat.cast_injective (R := ℝ) e)
  have cm : ContDiff ℝ 1 F := contDiff_const.add E.contDiff
  have hz' : F 0 ∈ U := by simpa [F] using hz
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (cm.continuous.continuousAt.preimage_mem_nhds
    (hu.mem_nhds hz'))
  have der : fderiv ℝ F 0 = E := (E.hasFDerivAt.const_add z).fderiv
  have unit (j : Fin k) : E (Pi.single j 1) = B j := by
    change B.equivFun.symm (Pi.single j 1) = _
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    simp [Pi.single_apply,B.equivFun_self,eq_comm]
  obtain ⟨G,R,hG,hR,h⟩ := JointAnchors.pulse_blocks W C q p hq hp hc hs hb central
    (s := ∅) ix isClosed_empty (by simp) (w := fun _ => 1) continuous_const
    (fun _ => zero_lt_one) (fun j _ => B j) (fun _ => continuousAt_const)
    (fun j => Eventually.of_forall fun n => by
      simp only [one_mul]
      exact (pulse_integrable n _).smul_const _)
    B.linearIndependent (Fintype.card_fin _) (fun _ => F) id
    (fun n _ j => by
      rw [der,unit]
      simp only [one_mul]
      exact ((profile n (x j)).integral_normed_smul volume (B j)).symm)
    (Eventually.of_forall fun _ => cm.contDiffAt)
    (Eventually.frequently (Eventually.of_forall fun _ _ =>
      ⟨δ,hd,fun v hv _ => hl (F v) (hδ (box_ball hd hv))⟩)) H D X Y hx hy
  rw [Fintype.card_fin] at lp lq
  exact ⟨p,q,hp,hq,cop,lp,lq,hr,joint_channel_exact X Y hG (fun j => (h j).1),
    joint_channel_exact Y X hR (fun j => (h j).2)⟩

end LieMemory
