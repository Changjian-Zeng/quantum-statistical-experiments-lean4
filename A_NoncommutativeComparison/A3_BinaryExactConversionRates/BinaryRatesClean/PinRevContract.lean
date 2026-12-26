import PinRevReading

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open PinnedRates (Pins scale)
variable {f : Packet (Option L) → ℝ}
variable {X Y : Option L → Sq D} {K : Sq D}

theorem branch_packet (hw : OpenPowers w) (hx : ∀ i, (X i).PosDef)
    (hy : ∀ i, (Y i).PosDef) (hk : Kᴴ * K ≤ 1) (e : K * Y none * Kᴴ = X none)
    (g : ∀ i, 0 < w i → (X (some i) * K)ᴴ * (X (some i) * K) ≤ (Y (some i))ᴴ * Y (some i))
    {a : ℝ≥0} (ha : 0 < a) (hl : a < 1) :
    ∃ Z : Packet (Option L), Pins w (packetOf Y hy) ((scale w ha (packetOf X hx)).sum Z) := by
  let V := exp (log (a:ℝ)/2) • K
  have hp := NNReal.coe_pos.mpr ha
  have hu : (a:ℝ) < 1 := hl
  obtain ⟨W,p,h⟩ := residual hk hp hu
  have q (i : L) : ∃ Z : Sq D, Z.PosDef ∧ Full (contractChannel V W h) (Y (some i))
      (fromBlocks (exp (-w i * log (a:ℝ) / 2) • X (some i)) 0 0 Z) (w i) 0 := by
    rcases lt_or_gt_of_ne (hw i).2.2 with n|s
    · exact residual_negative h p (hy _) n _
    exact residual_positive h (hy _) hp hu s (hw i).2.1 (g i s)
  choose Z hz b using q
  let P : Option L → Sq D := fun i => match i with
    | none => W * Y none * Wᴴ
    | some j => Z j
  have pp : ∀ i, (P i).PosDef := by
    rintro (_|i)
    · change (W * Y none * Wᴴ).PosDef
      rw [p.isHermitian.eq]
      exact surround p (hy _)
    exact hz i
  refine ⟨packetOf P pp,contractChannel V W h,?_,b⟩
  change (contractChannel V W h).apply (Y none) =
    fromBlocks ((a:ℝ) • X none) 0 0 (W * Y none * Wᴴ)
  rw [contract_apply]
  unfold V
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← exp_add,add_halves,exp_log hp,e]

theorem contract_order (hw : OpenPowers w) (r : Reverse w f) (hx : ∀ i, (X i).PosDef)
    (hy : ∀ i, (Y i).PosDef) (hk : Kᴴ * K ≤ 1) (e : K * Y none * Kᴴ = X none)
    (g : ∀ i, 0 < w i → (X (some i) * K)ᴴ * (X (some i) * K) ≤ (Y (some i))ᴴ * Y (some i)) :
    f (packetOf X hx) ≤ f (packetOf Y hy) := by
  by_contra! h
  have hp := (r.nn _).trans_lt h
  obtain ⟨a,ha,hl⟩ := exists_between ((div_lt_one hp).mpr h)
  have t := (div_nonneg (r.nn _) hp.le).trans_lt ha
  let c : ℝ≥0 := ⟨a,t.le⟩
  have hc : 0 < c := NNReal.coe_pos.mp t
  obtain ⟨Z,b⟩ := branch_packet hw hx hy hk e g hc hl
  have u := r.mono b
  rw [r.sum,r.scalar hc] at u
  exact ((div_lt_iff₀ hp).mp ha).not_ge (le_trans (le_add_of_nonneg_right (r.nn Z)) u)

theorem same_rows (hw : OpenPowers w) (r : Reverse w f) (hx : ∀ i, (X i).PosDef)
    (hy : ∀ i, (Y i).PosDef) (e : X none = Y none)
    (g : ∀ i, 0 < w i → X (some i) = Y (some i)) :
    f (packetOf X hx) = f (packetOf Y hy) := by
  apply le_antisymm
  · apply contract_order hw r hx hy (K := 1) (by simp) (by simp [e])
    intro i h
    rw [g i h,Matrix.mul_one]
  · apply contract_order hw r hy hx (K := 1) (by simp) (by simp [e])
    intro i h
    rw [g i h,Matrix.mul_one]

end PinRev
#print axioms PinRev.branch_packet
#print axioms PinRev.contract_order
#print axioms PinRev.same_rows