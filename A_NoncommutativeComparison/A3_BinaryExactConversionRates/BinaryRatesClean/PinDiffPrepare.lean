import PinDiffIdentity

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

theorem diff_card (m : ℕ) (hn : 0 < n) :
    log ((m:ℝ)^n + 1) ≤ (n:ℝ) * log (m+1) := by
  rw [← log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (show m^n + 1 ≤ (m+1)^n from Nat.succ_le_of_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self m) hn.ne'))

theorem diff_prepare [Finite L] (hw : OpenPowers w) (Y : Packet (Option L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∀ P : Sq (Fin n → Y.D), IsQuantumState P →
      ∃ Φ : CPTPMap Unit (Fin n → Y.D), Φ.apply 1 = P ∧
        ∀ i, Full Φ 1 (tensorPowerMat (Y.val (some i)) n) (w i) (n*C) := by
  obtain ⟨t,tp,g⟩ := diff_tail hw Y
  let k := Fintype.card Y.D
  refine ⟨log (k+1) + t,add_nonneg (log_nonneg (by simp)) tp,?_⟩
  intro n hn P hp
  let Φ := relabel (Equiv.refl Unit) (Equiv.punitProd (Fin n → Y.D)).symm (mixedPrep Unit hp)
  have e : Φ.apply 1 = P := by
    have a := relabel_apply (Equiv.refl Unit) (Equiv.punitProd (Fin n → Y.D)).symm
      (mixedPrep Unit hp) 1
    rw [mixed_apply,pinned_cut] at a
    exact a
  refine ⟨(CPTPMap.id _).comp Φ,by rw [CPTPMap.comp_apply,CPTPMap.id_apply,e],fun i => ?_⟩
  have c : Φ.krausLen = k^n := by
    change Fintype.card (Fin n → Y.D) = _
    rw [Fintype.card_fun,Fintype.card_fin]
  obtain ⟨lo,hi,ne⟩ := hw i
  have p := SingleSign.channel_bound_log Φ lo hi ne
  rw [c,Nat.cast_pow] at p
  rw [mul_add]
  exact (p.mono (diff_card k hn)).trans (g n i)

def diffAnchor (Y : Packet (Option L)) {P : Sq Y.D} (a : P.PosDef) : Packet (Option L) :=
  { D := Y.D
    val := fun i => match i with
      | none => P
      | some l => Y.val (some l)
    hp := by rintro (_|l); exact a; exact Y.hp _ }

theorem diff_weights (hw : OpenPowers w) (Y : Packet (Option L))
    {P Q : Sq Y.D} (a : P.PosDef) (b : Q.PosDef) (e : P + Q = Y.val none) :
    Pins w ((diffAnchor Y a).sum (diffAnchor Y b)) (shifted w (log 2) Y) := by
  refine ⟨JointLift.foldChannel Y.D,?_,?_⟩
  · change (JointLift.foldChannel Y.D).apply (fromBlocks P 0 0 Q) = Y.val none
    rw [JointLift.fold_apply]
    exact e
  · intro i
    have h := JointLift.full_fold (D:=Y.D) (a:=1/2) (b:=1/2)
      (by norm_num) (by norm_num) (by norm_num) (hw i).2.1
      (exp (-w i * log 2 / 2) • Y.val (some i))
    have r : JointLift.weight (1/2) (w i) (exp (-w i * log 2 / 2) • Y.val (some i)) =
        Y.val (some i) := by
      rw [JointLift.weight,rpow_def_of_pos (by norm_num : (0:ℝ)<1/2), one_div,log_inv,
        smul_smul,← exp_add,show -log 2 * (-w i / 2) + -w i * log 2 / 2 = 0 by ring,
        exp_zero,one_smul]
    rw [r] at h
    exact h

end PinnedRates
#print axioms PinnedRates.diff_card
#print axioms PinnedRates.diff_prepare
#print axioms PinnedRates.diffAnchor
#print axioms PinnedRates.diff_weights