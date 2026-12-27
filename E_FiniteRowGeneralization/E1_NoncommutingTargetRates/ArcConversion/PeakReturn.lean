import OrderPeak
import OrderFamily
import PacketSystems
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
variable {L : Type} [Fintype L] [DecidableEq L] {c : L → ℝ} {f : Packet L → ℝ} {b : L}

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem map_compare (T : CPTPMap I J) {A B : Sq I} (h : A ≤ B) :
    T.apply A ≤ T.apply B := by
  rw [← sub_nonneg]
  change 0 ≤ T.toLinearMap B - T.toLinearMap A
  rw [← map_sub]
  exact (T.apply_posSemidef (Matrix.le_iff.mp h)).nonneg

theorem map_strict (T : CPTPMap I J) {A B : Sq I} (ha : A.PosSemidef)
    (ht : (T.apply A).PosDef) (hb : B.PosDef) : (T.apply B).PosDef := by
  obtain ⟨u,v⟩ := RayForms.trace_dominate ha hb
  let t := (B⁻¹ * A).trace.re + 1
  have hp : 0 < t := add_pos_of_nonneg_of_pos u one_pos
  have e : T.apply A ≤ t • T.apply B := by
    have w := map_compare T (v.trans (show _ ≤ t • B from
      smul_le_smul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hb.posSemidef.nonneg))
    change T.apply A ≤ t • T.toLinearMap B
    rw [← Complex.coe_smul,← map_smul,Complex.coe_smul]
    exact w
  have h := ht.add_posSemidef (Matrix.le_iff.mp e)
  rw [add_sub_cancel] at h
  simpa [smul_smul,hp.ne'] using h.smul (inv_pos.mpr hp)

theorem Peak.return_bound (r : Peak c f) (hb : c b = 1) (hs : ∑ i, c i = 0)
    {P Q : Packet L} (hq : Nonempty Q.D) (h : Exact P.val Q.val) :
    radius b f P ≤ (Fintype.card Q.D : ℝ) * radius b f Q := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨S,ha,hw⟩ := family_return T (P.hp b) (Q.hp b) (hT b) P.hp Q.hp hT
  let W := fun i => S.apply ((mirror b Q).val i)
  have hp : ∀ i, (W i).PosDef := fun i =>
    map_strict S (Q.hp b).posSemidef (by rw [ha]; exact P.hp b) ((mirror b Q).hp i)
  let t := (Fintype.card Q.D : ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hq)
  have hi := inv_pos.mpr ht
  let V := fun i => anchorFactor b t⁻¹ i • (mirror b P).val i
  have hv : ∀ i, (V i).PosDef := fun i =>
    ((mirror b P).hp i).smul (anchorFactor_pos b hi i)
  have he : W b = t • V b := by
    change S.apply (mirrorAt b Q.val b) = t • anchorFactor b t⁻¹ b • mirrorAt b P.val b
    simp [mirrorAt, anchorFactor,smul_smul,ht.ne',ha]
  have le : ∀ i, i ≠ b → W i ≤ t • V i := by
    intro i h
    change S.apply (mirrorAt b Q.val i) ≤ t • anchorFactor b t⁻¹ i • mirrorAt b P.val i
    simpa [mirrorAt, anchorFactor,h,t] using hw i
  have z := (r.bound.background (show 0 < c b by rw [hb];exact one_pos) hp
    (fun i => (hv i).smul ht) he le).trans
    (r.mono (mirror b Q) _ ⟨S,fun i => rfl⟩)
  erw [r.uniform (.inr r.mono) hv ht,hs,rpow_zero,one_mul] at z
  change f (packetOf (fun i => anchorFactor b t⁻¹ i • (mirror b P).val i)
    (fun i => ((mirror b P).hp i).smul (anchorFactor_pos b hi i))) ≤ _ at z
  erw [r.bound.anchor b (mirror b P).hp hi,hb,rpow_one] at z
  exact (inv_mul_le_iff₀ ht).mp z

end OrderFamily
