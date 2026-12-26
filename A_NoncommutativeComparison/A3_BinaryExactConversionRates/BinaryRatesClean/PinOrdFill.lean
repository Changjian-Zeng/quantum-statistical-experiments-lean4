import PinTableOrder

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid (Packet Full OpenPowers full_self)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

open PinnedRates JointLift

variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

theorem fill_channel {a s : ℝ} (ha : 0 < a) (hu : s < 1) (Y : Sq D) :
    Full (foldChannel D)
      (fromBlocks Y 0 0 (exp (-s * log a / 2) • Y))
      (exp (-s * log (1+a) / 2) • Y) s 0 := by
  have h := add_pos one_pos ha
  have z : 1/(1+a) + a/(1+a) = 1 := by rw [← add_div,div_self h.ne']
  have t := full_fold (div_pos one_pos h) (div_pos ha h) z hu (JointLift.weight (1+a) s Y)
  obtain ⟨l,r⟩ := normalized_scales one_pos ha s Y
  rw [l,r,weight_one,JointLift.weight,JointLift.weight,
    Real.rpow_def_of_pos ha,Real.rpow_def_of_pos h,
    show log a * (-s/2) = -s * log a / 2 by ring,
    show log (1+a) * (-s/2) = -s * log (1+a) / 2 by ring] at t
  exact t

theorem fill_order (hw : OpenPowers w) {X Y : Packet (Option L)} (h : Dominates w X Y)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ T : Packet (Option L), Pins w (X.sum T)
      (PinnedRates.scale w (add_pos one_pos hc) Y) := by
  obtain ⟨Φ,e,q⟩ := h
  let R := (c:ℝ) • Y.val none + (Y.val none - Φ.apply (X.val none))
  have p : R.PosDef :=
    ((Y.hp none).smul (NNReal.coe_pos.mpr hc)).add_posSemidef (Matrix.le_iff.mp e)
  let T : Packet (Option L) := {
    D := Y.D
    val := fun i => match i with
      | none => R
      | some j => exp (-w j * log c / 2) • Y.val (some j)
    hp := by
      rintro (_|j)
      · exact p
      · exact (Y.hp (some j)).smul (exp_pos _) }
  let Ψ := sumChannel Φ (CPTPMap.id Y.D)
  refine ⟨T,(foldChannel Y.D).comp Ψ,?_,?_⟩
  · change ((foldChannel Y.D).comp (sumChannel Φ (CPTPMap.id Y.D))).apply
      (fromBlocks (X.val none) 0 0 R) = ((↑(1+c : ℝ≥0)):ℝ) • Y.val none
    rw [CPTPMap.comp_apply,JointLift.sum_apply,CPTPMap.id_apply,fold_apply,NNReal.coe_add,
      NNReal.coe_one,add_smul,one_smul]
    change Φ.apply (X.val none) + R = _
    unfold R
    abel
  · intro i
    let Z := exp (-w i * log c / 2) • Y.val (some i)
    have a := full_sum (q i) (full_self Z (w i)) (hw i).2.1
    have b := fill_channel (NNReal.coe_pos.mpr hc) (hw i).2.1 (Y.val (some i))
    change Full ((foldChannel Y.D).comp Ψ)
      (fromBlocks (X.val (some i)) 0 0 Z)
      (exp (-w i * log ((↑(1+c : ℝ≥0)):ℝ) / 2) • Y.val (some i)) (w i) 0
    rw [NNReal.coe_add,NNReal.coe_one]
    simpa only [add_zero] using a.trans b

theorem fill_mono (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ σ : Space w →+* ℝ, (∀ x, 0 ≤ σ x) →
      (∀ (c : ℝ≥0) (x), σ (c • x) = (c : ℝ) * σ x) →
      (∀ a b, Below w a b → σ a ≤ σ b) →
      ∀ {X Y : Packet (Option L)}, Dominates w X Y → σ (tag w X) ≤ σ (tag w Y) := by
  intro inst alg σ pn sc mono X Y d
  have lim : Tendsto (fun a : ℝ => (1+a) * σ (tag w Y))
      (𝓝[>] 0) (𝓝 ((1+0) * σ (tag w Y))) :=
    ((continuous_const.add continuous_id).mul continuous_const).continuousWithinAt
  rw [add_zero,one_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  let c : ℝ≥0 := ⟨a,(show 0 < a from ha).le⟩
  have hc : 0 < c := ha
  obtain ⟨T,h⟩ := fill_order hw d hc
  have z : Below w (tag w X + tag w T) ((1+c) • tag w Y) := by
    rw [smul_tag hw (add_pos one_pos hc)]
    exact below_tag.mpr h
  have u := mono _ _ z
  rw [map_add,sc,NNReal.coe_add,NNReal.coe_one] at u
  exact (le_add_of_nonneg_right (pn _)).trans u

end PinOrd
#print axioms PinOrd.fill_channel
#print axioms PinOrd.fill_order
#print axioms PinOrd.fill_mono
