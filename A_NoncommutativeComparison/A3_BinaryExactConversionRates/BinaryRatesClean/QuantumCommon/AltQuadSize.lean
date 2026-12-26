import SmallWindows

/-! Dimension bounds for two one-sided representations of a block. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
set_option maxHeartbeats 450000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    {n m a b k : ℕ} {r d c e : ℝ} {C : ℕ → ℝ}

omit [DecidableEq I] in
theorem altQuadSize_card (u : WinFace X) : Fintype.card u.W ≤ Fintype.card I := by
  have h := (rank_mul_le_right u.columnᴴ u.column).trans (rank_le_card_height _)
  rwa [winFaceSwap_gram,rank_one] at h

section
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D}
    (hR : ∀ i, IsQuantumState (R i)) (hS : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) n) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) m))
    (u : WinFace R) (v : WinFace S) (Ψ : CPTPMap u.W v.W) (h : WinMeets u v Ψ c)

theorem altQuadSize_via :
    (winVia hR hS pre post u v Ψ h).dim ≤ Fintype.card H * Fintype.card D := by
  change Fintype.card (u.W × v.W) ≤ _
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (altQuadSize_card u) (altQuadSize_card v)

theorem altQuadSize_via_rank :
    (winVia hR hS pre post u v Ψ h).dim = (R 1).rank * (S 1).rank := by
  change Fintype.card (u.W × v.W) = _
  rw [Fintype.card_prod, winFace_anchor_card u (hR 1).1.1, winFace_anchor_card v (hS 1).1.1]

end

/-- The representations and the channel may change with the block length.
    All hypotheses for one length use the same pair of representations. -/
def AltSizeBlock (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) (c e : ℝ) : Prop :=
  ∃ (H D : Type) (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype D) (_ : DecidableEq D)
    (R : Fin 2 → Sq H) (S : Fin 2 → Sq D) (u : WinFace R) (v : WinFace S),
    (∀ i, IsQuantumState (R i)) ∧ (∀ i, IsQuantumState (S i)) ∧
    Exact (fun i => tensorPowerMat (X i) n) R ∧ Exact S (fun i => tensorPowerMat (Y i) m) ∧
    (Fintype.card H : ℝ) * Fintype.card D ≤ e ∧ ∃ Ψ, WinMeets u v Ψ c

theorem altQuadSize_joint (h : AltSizeBlock X Y n m c e) :
    ∃ w : WinJoint X Y n m c, (w.dim:ℝ) ≤ e := by
  obtain ⟨H,D,fH,dH,fD,dD,R,S,u,v,hR,hS,pre,post,hb,Ψ,hΨ⟩ := h
  refine ⟨winVia hR hS pre post u v Ψ hΨ, le_trans ?_ hb⟩
  exact_mod_cast altQuadSize_via hR hS pre post u v Ψ hΨ

theorem altQuadSize_rate
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hr : 0 < r)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (hc : limsup (fun L : ℕ => Real.log (C L) / L) atTop <
      (-Real.log (binFailure X)) * (b/r-a))
    (h : ∃ᶠ L : ℕ in atTop, AltSizeBlock X Y (a*L) (b*L) (C L) (d * ((L:ℝ)+1)^k)) :
    EventuallyFloor (plainBlocks X Y) r :=
  winLimit_joint (d := d) (k := k) hx hy hs ha hr hb hc (h.mono fun _ => altQuadSize_joint)

end QuantumCommon
