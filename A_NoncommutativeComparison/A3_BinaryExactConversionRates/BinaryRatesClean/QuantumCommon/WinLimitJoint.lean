import QuantumCommon.WinLimitStrict
import QuantumCommon.WinJointAuto

/-! Strict asymptotic delivery from arbitrarily large joint presentations.
The chosen channel, scale and finite window are fixed before repetition. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r d : ℝ}
    {a b k : ℕ} {C e : ℕ → ℝ}

/-- A single explicit block satisfying the margin already suffices. -/
theorem winLimit_joint_finite {L : ℕ} {c : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r) (hl : 0 < L)
    (w : WinJoint X Y (a*L) (b*L) c)
    (hm : Real.log 16 + Real.log c + Real.log w.dim + (-Real.log (binFailure X)) ≤
      L * ((-Real.log (binFailure X)) * (b/r-a))) :
    EventuallyFloor (plainBlocks X Y) r := by
  obtain ⟨p,K,hp,⟨hw⟩⟩ := winJoint_auto w
  have hq : 0 < binFailure X := winLimit_miss (hx 0) (hx 1) hs.le
  have hu : binFailure X < 1 := binMiss_lt (hx 0) hs.not_ge
  have hlog := winLimit_log hw.scale (mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg _))
  obtain ⟨hd,hlt⟩ := winLimit_finite hq hu ha hr hl hw.scale
    ((add_le_add hlog le_rfl).trans hm)
  have ht := binWitness_delivery hx hy hu hw
  unfold BinOutput at ht
  exact ht.rate hd r hr.le hlt

theorem winLimit_joint_witness
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L), (w.dim:ℝ) ≤ e L) :
    ∃ᶠ L : ℕ in atTop, ∃ c : ℝ, c ≤ 16*C L*e L ∧
      ∃ K, Nonempty (BinWitness X Y (a*L) (b*L) K c) := by
  refine h.mono ?_
  rintro L ⟨w,hw⟩
  obtain ⟨p,K,hp,hk⟩ := winJoint_auto w
  exact ⟨_,mul_le_mul hp.le hw (Nat.cast_nonneg _) ((by positivity : (0:ℝ) ≤ 2^p).trans hp.le),
    K,hk⟩

theorem winLimit_joint_subexp
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      Real.log (C L) ≤ L * ((-Real.log (binFailure X)) * (b/r-a)-ε))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε)
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L), (w.dim:ℝ) ≤ e L) :
    EventuallyFloor (plainBlocks X Y) r :=
  winLimit_rate hx hy (winLimit_miss (hx 0) (hx 1) hs.le) (binMiss_lt (hx 0) hs.not_ge)
    ha hr hc he (winLimit_joint_witness h)

theorem winLimit_joint
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (hc : limsup (fun L : ℕ => Real.log (C L) / L) atTop <
      (-Real.log (binFailure X)) * (b/r-a))
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L),
      (w.dim:ℝ) ≤ d * ((L:ℝ)+1)^k) :
    EventuallyFloor (plainBlocks X Y) r := by
  have hd : 0 < d := by
    obtain ⟨L,w,hw⟩ := h.exists
    have hp : (0:ℝ) < w.dim := by
      unfold WinJoint.dim
      exact_mod_cast (Fintype.card_pos (α := w.W × w.F))
    exact pos_of_mul_pos_left (hp.trans_le hw) (by positivity)
  exact winLimit_joint_subexp (e := fun L => d * ((L:ℝ)+1)^k) hx hy hs ha hr
    (winLimit_limsup hb hc) (winLimit_poly (c := d) (k := k)
      (Eventually.of_forall fun L => ⟨by positivity,le_rfl⟩)) h

end QuantumCommon
