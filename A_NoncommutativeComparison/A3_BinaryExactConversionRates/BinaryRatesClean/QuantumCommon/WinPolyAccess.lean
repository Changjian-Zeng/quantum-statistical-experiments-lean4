import QuantumCommon.WinFaceGrid
import QuantumCommon.WinPolyGrid
import QuantumCommon.WinVia

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def WinFits (u : WinFace X) (v : WinFace Y) (c L : ℝ) : Prop :=
  (∀ i, |Real.log ((u.weakPos.1.eigenvalues i)⁻¹)| ≤ L) ∧
  (∀ j, |Real.log (c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹)| ≤ L)

theorem winPoly_meets {L r : ℝ} {N : ℕ} (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) (hr : 1 < r)
    (hw : WinFits u v c L) (hn : WinSize L r N)
    (Ψ : CPTPMap u.W v.W) (hΨ : Ψ.apply u.core = v.core)
    (hq : ∀ q ∈ winNetNat N, WinReads u v Ψ c (q:ℝ)) : WinMeets u v Ψ (c*r*r) := by
  refine ⟨hΨ,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hr.le) hr.le,?_⟩
  obtain ⟨V,hv,_,hF⟩ := winPsi Ψ v.hj v.weakPos
  have h := winPoly_grid
    (P := binEffects ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
    (Q := winSpecQ v.weakPos V) (binEffects_psd _) (winSpecQ_psd v.weakPos V)
    ((winGram u.weakPos u.hj).trans (winSpecQ_sum v.weakPos hv).symm)
    u.weakPos.eigenvalues_pos v.weakPos.eigenvalues_pos (by linarith : 0 < c) hr hw.1 hw.2 hn
  have he (s : ℝ) (a : ℝ) : WinSample
      (binEffects ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
      (winSpecQ v.weakPos V) u.weakPos.1.eigenvalues v.weakPos.1.eigenvalues a s ↔
      WinReads u v Ψ a s := by
    unfold WinSample WinReads
    rw [hF,← winFace_read u hx s,← winFace_read v hy s]
    rfl
  intro s hl hu hn
  apply (he s _).mp
  exact h (fun q hq' => (he _ _).mpr (hq q hq')) s hl hu hn

variable {D H : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {r : ℝ} {L : ℝ} {N : ℕ}

theorem winPoly_rate {a b l : ℕ} {z : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fun i => tensorPowerMat (X i) (a*l)) R)
    (post : Exact S (fun i => tensorPowerMat (Y i) (b*l)))
    (u : WinFace R) (v : WinFace S) (hc : 1 ≤ c) (hslack : 1 < r)
    (hw : WinFits u v c L) (hn : WinSize L r N)
    (Ψ : CPTPMap u.W v.W) (hΨ : Ψ.apply u.core = v.core)
    (hq : ∀ q ∈ winNetNat N, WinReads u v Ψ c (q:ℝ))
    (hm : Real.log 16 + Real.log (c*r*r) + Real.log (choiOnPairs Ψ.toLinearMap).rank +
        (-Real.log (binFailure X)) ≤ l * ((-Real.log (binFailure X)) * (b/z-a))) :
    EventuallyFloor (plainBlocks X Y) z :=
  winVia_rate hx hy hX ha hz hl hr hs pre post u v Ψ
    (winPoly_meets (hr 0).1 (hs 0).1 u v hc hslack hw hn Ψ hΨ hq) hm

end QuantumCommon
