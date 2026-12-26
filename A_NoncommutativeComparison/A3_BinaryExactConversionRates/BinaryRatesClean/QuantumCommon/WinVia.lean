import QuantumCommon.WinFaceTest
import QuantumCommon.WinKrausRank
import QuantumCommon.WinKrausLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}

variable {D H : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D}

/-- Only the two displayed one-sided changes of representation are used.
    The decoded output is independent of the channel chosen on the cores. -/
def winVia (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) n) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) m))
    (u : WinFace R) (v : WinFace S) (Ψ : CPTPMap u.W v.W)
    (h : WinMeets u v Ψ c) : WinJoint X Y n m c := by
  have ht := winFace_full u hr
  have hf := winFace_full v hs
  refine ⟨u.H,v.H,u.W,v.W,u.weak,v.weak,u.core,u.J,v.J,Ψ,
    ht.1,hf.1,u.hj,v.hj,h.2.1,exact_trans pre ht.2.2.1,?_,?_⟩
  · rw [h.1]
    exact exact_trans hf.2.2.2 post
  · intro s hl hu hn
    change (s⁻¹ • (winPower u.weakPos u.J s -
      (c^(-s)) • meanDualApply Ψ (winPower v.weakPos v.J s))).PosSemidef
    rw [winFace_read u (hr 0).1,winFace_read v (hs 0).1]
    exact h.2.2 s hl hu hn

theorem winVia_witness (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) n) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) m))
    (u : WinFace R) (v : WinFace S) (Ψ : CPTPMap u.W v.W)
    (h : WinMeets u v Ψ c) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧ Nonempty
      (BinWitness X Y n m K (2^p * ((choiOnPairs Ψ.toLinearMap).rank:ℝ))) := by
  rw [← winKraus_rank]
  exact winKraus_best (winVia hr hs pre post u v Ψ h)

theorem winVia_rate {a b l : ℕ} {z : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) (a*l)) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) (b*l)))
    (u : WinFace R) (v : WinFace S) (Ψ : CPTPMap u.W v.W)
    (h : WinMeets u v Ψ c)
    (hm : Real.log 16 + Real.log c + Real.log (choiOnPairs Ψ.toLinearMap).rank +
      (-Real.log (binFailure X)) ≤ l * ((-Real.log (binFailure X)) * (b/z-a))) :
    EventuallyFloor (plainBlocks X Y) z := by
  rw [← winKraus_rank] at hm
  exact winKraus_limit_finite hx hy hX ha hz hl (winVia hr hs pre post u v Ψ h) hm

end QuantumCommon
