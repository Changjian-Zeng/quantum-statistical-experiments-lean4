import QuantumCommon.WinLimitStrict
import QuantumCommon.WinKraus

/-! The bound may be imposed directly on the shortest Kraus family.
The two anchor spaces need no separate size estimates. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r d : ℝ}
    {a b k : ℕ} {C e : ℕ → ℝ}

/-- A single explicit block satisfying the margin already suffices. -/
theorem winKraus_limit_finite {L : ℕ} {c : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r) (hl : 0 < L)
    (w : WinJoint X Y (a*L) (b*L) c)
    (hm : Real.log 16 + Real.log c + Real.log (winKrausCount w.Ψ) + (-Real.log (binFailure X)) ≤
      L * ((-Real.log (binFailure X)) * (b/r-a))) :
    EventuallyFloor (plainBlocks X Y) r := by
  obtain ⟨p,K,hp,⟨hw⟩⟩ := winKraus_best w
  have hq : 0 < binFailure X := winLimit_miss (hx 0) (hx 1) hs.le
  have hu : binFailure X < 1 := binMiss_lt (hx 0) hs.not_ge
  have hlog := winLimit_log hw.scale (mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg _))
  obtain ⟨hd,hlt⟩ := winLimit_finite hq hu ha hr hl hw.scale
    ((add_le_add hlog le_rfl).trans hm)
  have ht := binWitness_delivery hx hy hu hw
  unfold BinOutput at ht
  exact ht.rate hd r hr.le hlt

theorem winKraus_limit_witness
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L), ((winKrausCount w.Ψ):ℝ) ≤ e L) :
    ∃ᶠ L : ℕ in atTop, ∃ c : ℝ, c ≤ 16*C L*e L ∧
      ∃ K, Nonempty (BinWitness X Y (a*L) (b*L) K c) := by
  refine h.mono ?_
  rintro L ⟨w,hw⟩
  obtain ⟨p,K,hp,hk⟩ := winKraus_best w
  exact ⟨_,mul_le_mul hp.le hw (Nat.cast_nonneg _) ((by positivity : (0:ℝ) ≤ 2^p).trans hp.le),
    K,hk⟩

theorem winKraus_limit_subexp
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      Real.log (C L) ≤ L * ((-Real.log (binFailure X)) * (b/r-a)-ε))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε)
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L), ((winKrausCount w.Ψ):ℝ) ≤ e L) :
    EventuallyFloor (plainBlocks X Y) r :=
  winLimit_rate hx hy (winLimit_miss (hx 0) (hx 1) hs.le) (binMiss_lt (hx 0) hs.not_ge)
    ha hr hc he (winKraus_limit_witness h)

theorem winKraus_limit
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (hc : limsup (fun L : ℕ => Real.log (C L) / L) atTop <
      (-Real.log (binFailure X)) * (b/r-a))
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L),
      ((winKrausCount w.Ψ):ℝ) ≤ d * ((L:ℝ)+1)^k) :
    EventuallyFloor (plainBlocks X Y) r := by
  have hd : 0 < d := by
    obtain ⟨L,w,hw⟩ := h.exists
    have hp : (0:ℝ) < (winKrausCount w.Ψ) := by exact_mod_cast winKrausCount_pos w.Ψ
    exact pos_of_mul_pos_left (hp.trans_le hw) (by positivity)
  exact winKraus_limit_subexp (e := fun L => d * ((L:ℝ)+1)^k) hx hy hs ha hr
    (winLimit_limsup hb hc) (winLimit_poly (c := d) (k := k)
      (Eventually.of_forall fun L => ⟨by positivity,le_rfl⟩)) h

theorem winKraus_limit_given
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (hc : limsup (fun L : ℕ => Real.log (C L) / L) atTop <
      (-Real.log (binFailure X)) * (b/r-a))
    (h : ∃ᶠ L : ℕ in atTop, ∃ w : WinJoint X Y (a*L) (b*L) (C L),
      (w.Ψ.krausLen:ℝ) ≤ d * ((L:ℝ)+1)^k) :
    EventuallyFloor (plainBlocks X Y) r := by
  apply winKraus_limit (d := d) (k := k) hx hy hs ha hr hb hc
  refine h.mono ?_
  rintro L ⟨w,hw⟩
  exact ⟨w,(Nat.cast_le.mpr ((winKrausCount_le w.Ψ).trans (min_le_right _ _))).trans hw⟩

end QuantumCommon
