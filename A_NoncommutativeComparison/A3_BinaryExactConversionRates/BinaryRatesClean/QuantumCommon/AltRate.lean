import QuantumCommon.AltDelivery
import QuantumCommon.AltQuadSpeedPower
import QuantumCommon.AltQuadMonoGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def AltBox (u : WinFace X) (v : WinFace Y) (c : ℝ) (N : ℕ) : Prop :=
  ∃ (j : AltGridEntry u v N) (L : u.W × v.W → u.W × v.W → ℚ × ℚ) (r : ℚ),
    altBoxCheck (altCheck u v c j.q j.z j.w) L r

theorem altBox_iff (u : WinFace X) (v : WinFace Y) (c : ℝ) (N : ℕ) :
    AltBox u v c N ↔ AltFails u v c (winNetNat N) := by
  constructor
  · rintro ⟨j,L,r,h⟩
    exact ⟨j.m,j.bound,j.q,j.z,j.w,
      (altPosDef_iff_rat_box (altSlack_hermitian _ _ _)).mpr ⟨L,r,h⟩⟩
  · rintro ⟨m,hm,q,z,w,h⟩
    exact ⟨⟨m,hm,q,z,w⟩,(altPosDef_iff_rat_box h.1).mp h⟩

theorem altBox_global (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (¬ ∃ Ψ, WinMeets u v Ψ c) ↔ ∃ N : ℕ, 2 ≤ N ∧ AltBox u v c N := by
  simp only [altBox_iff,altFails_global hx hy u v hc]

omit [DecidableEq I] in
theorem altRank_log (A : Sq I) : Real.log (A.rank : ℝ) ≤ Real.log (Fintype.card I) := by
  rcases (Nat.zero_le A.rank).eq_or_lt with h|h
  · rw [← h,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast A.rank_le_card_height)

variable {D H : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {r L : ℝ} {N : ℕ}

/-- Failure concerns the specified grid and representations only. Under
    the displayed size assumptions its absence suffices for the rate. -/
theorem altRate_or_box {a b l : ℕ} {z : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) (a*l)) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) (b*l)))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r)
    (hw : WinFits u v c L) (hn : WinSize L r N)
    (hm : Real.log 16 + Real.log (c*r*r) + Real.log (Fintype.card (u.W × v.W)) +
        (-Real.log (binFailure X)) ≤ l * ((-Real.log (binFailure X)) * (b/z-a))) :
    AltBox u v c N ∨ EventuallyFloor (plainBlocks X Y) z := by
  rw [altBox_iff,altFails_iff (hr 0).1 (hs 0).1]
  by_cases h : ∃ C, WinSDP u v c (winNetNat N) C
  · obtain ⟨C,hC⟩ := h
    exact Or.inr (winSDP_rate hx hy hX ha hz hl hr hs pre post u v hc hslack hw hn hC
      (by linarith only [hm,altRank_log C]))
  · exact Or.inl (not_exists.mp h)

end QuantumCommon
