import PinnedBound
import MixedFull

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid Real Filter
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ}

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

theorem pinned_full_common {Φ : CPTPMap D J} {X : Sq D} {Y : Sq J}
    {s t : ℝ} (h : Full Φ X Y s t) (r : ℝ) : Full Φ (r • X) (r • Y) s t := by
  intro I fi di
  simpa only [smul_kronecker,kronecker_smul] using h.weight (r • (1:Sq I))

theorem pinned_full_input {Φ : CPTPMap D J} {X : Sq D} {Y : Sq J}
    {s t : ℝ} (hu : s < 1) (h : Full Φ X Y s t) :
    Full Φ (exp (-s * (-t) / 2) • X) Y s 0 := by
  have a := pinned_full_common ((full_scale hu).mpr h) (exp (-s * (-t) / 2))
  rwa [smul_smul,← exp_add,show -s * (-t) / 2 + -s * t / 2 = 0 by ring,exp_zero,one_smul] at a

omit [Fintype D] [DecidableEq D] in
theorem pinned_cut (Z : Sq D) :
    ((1:Sq Unit) ⊗ₖ Z).submatrix (Equiv.punitProd D).symm (Equiv.punitProd D).symm = Z := by
  ext i j : 1
  change (1:Sq Unit) () () * Z i j = Z i j
  rw [Matrix.one_apply_eq,one_mul]

theorem pinned_drop [Nonempty D] {Z : Sq D} (hz : Z.PosDef)
    {s : ℝ} (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :
    ∀ᶠ t : ℝ in atTop, Full
      (relabel (Equiv.punitProd D).symm (Equiv.refl Unit) (partialChannel Unit D))
      Z (exp (-s * t / 2) • (1:Sq Unit)) s 0 := by
  obtain ⟨P,x,_,p,tr,hx,_,e,_⟩ := joint_spectrum hz hz.posSemidef rfl
  let y (j : D) := x j ^ (-2/s)
  have pos (j : D) : 0 < y j := rpow_pos_of_pos (hx j) _
  have a := (drop_full p tr pos lo hi ne (1:Sq Unit)).move hi
    (Equiv.punitProd D).symm (Equiv.refl Unit)
  have r : (fun j => y j ^ (-s/2)) = x := by
    funext j
    unfold y
    rw [← rpow_mul (hx j).le,show (-2/s)*(-s/2) = 1 by field_simp,rpow_one]
  rw [pinned_cut,r,e] at a
  filter_upwards [eventually_ge_atTop (log (∑ j, y j))] with t ht
  exact (full_scale hi).mpr (a.mono ht)

theorem pinned_prepare [Nonempty D] {A Z : Sq D} (ha : IsQuantumState A)
    (pa : A.PosDef) (pz : Z.PosDef) {s : ℝ} (hi : s < 1) (ne : s ≠ 0) :
    ∀ᶠ t : ℝ in atTop, Full
      (relabel (Equiv.refl Unit) (Equiv.punitProd D).symm (AnchorLift.mixedPrep Unit ha))
      (exp (-s * (-t) / 2) • (1:Sq Unit)) Z s 0 := by
  have a := (AnchorLift.mixed_full ha pa pz hi ne (1:Sq Unit)).move hi
    (Equiv.refl Unit) (Equiv.punitProd D).symm
  rw [pinned_cut] at a
  filter_upwards [eventually_ge_atTop (log (gauge s (Z*A*Zᴴ)) / s)] with t ht
  exact pinned_full_input hi (a.mono ht)

theorem pinned_box [Finite L] (hw : OpenPowers w) (X : Packet (Option L))
    (h : (X.val none).trace = 1) :
    ∃ a b : ℝ, Pins w (shiftPacket w a) X ∧ Pins w X (shiftPacket w b) := by
  have : Nonempty X.D := by
    by_contra! e
    simp [Matrix.trace] at h
  have ha : IsQuantumState (X.val none) := ⟨(X.hp none).posSemidef,h⟩
  let P := relabel (Equiv.refl Unit) (Equiv.punitProd X.D).symm (AnchorLift.mixedPrep Unit ha)
  let Q := relabel (Equiv.punitProd X.D).symm (Equiv.refl Unit) (partialChannel Unit X.D)
  have p : P.apply (1:Sq Unit) = X.val none := by
    have a := relabel_apply (Equiv.refl Unit) (Equiv.punitProd X.D).symm
      (AnchorLift.mixedPrep Unit ha) 1
    rw [AnchorLift.mixed_apply,pinned_cut] at a
    exact a
  have q : Q.apply (X.val none) = (1:Sq Unit) := by
    have a := Q.apply_trace (X.val none)
    rw [h] at a
    ext ⟨⟩ ⟨⟩ : 1
    simpa [Matrix.trace] using a
  have both : ∀ᶠ t : ℝ in atTop, ∀ i,
      Full P (exp (-w i * (-t) / 2) • (1:Sq Unit)) (X.val (some i)) (w i) 0 ∧
      Full Q (X.val (some i)) (exp (-w i * t / 2) • (1:Sq Unit)) (w i) 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨lo,hi,ne⟩ := hw i
    exact (pinned_prepare ha (X.hp none) (X.hp (some i)) hi ne).and
      (pinned_drop (X.hp (some i)) lo hi ne)
  obtain ⟨t,v⟩ := both.exists
  exact ⟨-t,t,⟨P,p,fun i => (v i).1⟩,⟨Q,q,fun i => (v i).2⟩⟩

theorem pinned_box_re [Finite L] (hw : OpenPowers w) (X : Packet (Option L))
    (h : (X.val none).trace.re = 1) :
    ∃ a b : ℝ, Pins w (shiftPacket w a) X ∧ Pins w X (shiftPacket w b) := by
  apply pinned_box hw X
  apply Complex.ext
  · exact h
  · exact (Complex.nonneg_iff.mp (X.hp none).posSemidef.trace_nonneg).2.symm

end PinnedRates
#print axioms PinnedRates.pinned_full_common
#print axioms PinnedRates.pinned_full_input
#print axioms PinnedRates.pinned_cut
#print axioms PinnedRates.pinned_drop
#print axioms PinnedRates.pinned_prepare
#print axioms PinnedRates.pinned_box
#print axioms PinnedRates.pinned_box_re