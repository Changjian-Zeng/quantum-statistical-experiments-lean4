import QuantumCommon.WinSDP
import QuantumCommon.WinPolyDelivery

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}

variable {D H : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {r L : ℝ} {N : ℕ}

theorem winSDP_delivery (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) n) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) m))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r)
    (hw : WinFits u v c L) (hn : WinSize L r N)
    {C : Sq (u.W × v.W)} (h : WinSDP u v c (winNetNat N) C) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*(c*r*r) ∧ BinOutput X Y n m K (2^p * (C.rank:ℝ)) := by
  obtain ⟨Ψ,rfl,hΨ,hq⟩ := winSDP_iff.mp h
  have he := winPoly_meets (hr 0).1 (hs 0).1 u v hc hslack hw hn Ψ hΨ hq
  obtain ⟨p,K,hp,⟨w⟩⟩ := winVia_witness hr hs pre post u v Ψ he
  exact ⟨p,K,hp,binWitness_delivery hx hy hu w⟩

theorem winSDP_rate {a b l : ℕ} {z : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) (a*l)) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) (b*l)))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r)
    (hw : WinFits u v c L) (hn : WinSize L r N)
    {C : Sq (u.W × v.W)} (h : WinSDP u v c (winNetNat N) C)
    (hm : Real.log 16 + Real.log (c*r*r) + Real.log C.rank +
        (-Real.log (binFailure X)) ≤ l * ((-Real.log (binFailure X)) * (b/z-a))) :
    EventuallyFloor (plainBlocks X Y) z := by
  obtain ⟨Ψ,rfl,hΨ,hq⟩ := winSDP_iff.mp h
  exact winPoly_rate hx hy hX ha hz hl hr hs pre post u v hc hslack hw hn Ψ hΨ hq hm

/-- One finite matrix for every test on the chosen grid.
    The output bound does not require a separate rank assumption. -/
theorem winSDP_uniform (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) :
    ∃ A B M : ℕ, ∀ l : ℕ, ∃ N : ℕ, (winNetNat N).card ≤ M*(l+1)^2 ∧
      ∀ n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m))
        (c : ℝ), 1 ≤ c → c ≤ 2^l →
      (∃ C, WinSDP u v c (winNetNat N) C) →
      let q := binFailure X
      let start := binFlagCount 2 q + 3 * (l+5+max (A*n) (B*m))^3 * binFlagCount (3/2) q
      let repair := binFlagCount (4*c) q + binFlagCount (Fintype.card (u.W × v.W)) q +
        4 * binFlagCount 2 q
      ∀ j : ℕ, plainBlocks X Y j (m*((j-start)/(n+repair))) := by
  obtain ⟨A,B,M,h⟩ := winPoly_delivery hx hy hu
  refine ⟨A,B,M,fun l => ?_⟩
  obtain ⟨N,hN,hf⟩ := h l
  refine ⟨N,hN,fun n m hn hm u v c hc hc' he => ?_⟩
  obtain ⟨C,hC⟩ := he
  obtain ⟨Ψ,_,hΨ,hq⟩ := winSDP_iff.mp hC
  exact hf n m hn hm u v c hc hc' Ψ hΨ hq

end QuantumCommon
