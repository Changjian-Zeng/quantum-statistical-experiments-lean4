import QuantumCommon.WinVia
import QuantumCommon.WinFaceGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}

variable {D H : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {r : ℝ}

/-- The entire finite test set precedes the choice of a single common channel.
    Neither the original support dimensions nor the recovery environment
    enter the Choi rank in the estimate. -/
theorem winFinite {a b l : ℕ} {z : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) (a*l)) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) (b*l)))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r) :
    ∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q) ∧
      ∀ Ψ : CPTPMap u.W v.W, Ψ.apply u.core = v.core →
      (∀ q ∈ T, WinReads u v Ψ c (q:ℝ)) →
      Real.log 16 + Real.log (c*r*r) + Real.log (choiOnPairs Ψ.toLinearMap).rank +
        (-Real.log (binFailure X)) ≤ l * ((-Real.log (binFailure X)) * (b/z-a)) →
      EventuallyFloor (plainBlocks X Y) z := by
  obtain ⟨T,hT,h⟩ := winFace_grid (hr 0).1 (hs 0).1 u v hc hslack
  exact ⟨T,hT,fun Ψ hΨ hq =>
    winVia_rate hx hy hX ha hz hl hr hs pre post u v Ψ (h Ψ hΨ hq)⟩

theorem winFinite_witness (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) n) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) m))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r) :
    ∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q) ∧
      ∀ Ψ : CPTPMap u.W v.W, Ψ.apply u.core = v.core →
      (∀ q ∈ T, WinReads u v Ψ c (q:ℝ)) →
      ∃ p K : ℕ, (2:ℝ)^p < 16*(c*r*r) ∧ Nonempty
        (BinWitness X Y n m K (2^p * ((choiOnPairs Ψ.toLinearMap).rank:ℝ))) := by
  obtain ⟨T,hT,h⟩ := winFace_grid (hr 0).1 (hs 0).1 u v hc hslack
  exact ⟨T,hT,fun Ψ hΨ hq =>
    winVia_witness hr hs pre post u v Ψ (h Ψ hΨ hq)⟩

end QuantumCommon
