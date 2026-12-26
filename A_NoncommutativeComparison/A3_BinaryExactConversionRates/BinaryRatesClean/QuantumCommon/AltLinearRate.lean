import QuantumCommon.AltScaleRate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


open Real Filter
variable {a b : ℕ} {z : ℝ}

/-- A linear denominator in the block length suffices for a fixed
    positive per-copy margin. All dimensions are still charged. -/
theorem altRate_linear (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, 2 ≤ P ∧
      ((∃ᶠ l : ℕ in atTop,
        ∃ (u : WinFace (fun i => tensorPowerMat (X i) (a*l)))
          (v : WinFace (fun i => tensorPowerMat (Y i) (b*l))),
            log (altCut u v (winNetNat (P*l))) + log (Fintype.card (u.W × v.W)) ≤
              l * ((-log (binFailure X)) * (b/z-a) - ε)) →
        EventuallyFloor (plainBlocks X Y) z) := by
  obtain ⟨D,_,hD⟩ := altRate_finite (b := b) hx hy hs ha hz
  obtain ⟨P,hP⟩ := exists_nat_gt (max (2:ℝ) (D/(ε/2)))
  have hp : 2 ≤ P := by exact_mod_cast ((le_max_left _ _).trans hP.le)
  have hp' := (div_le_iff₀ (half_pos he)).mp ((le_max_right _ _).trans hP.le)
  obtain ⟨M,hM⟩ := exists_nat_gt ((log 16 + (-log (binFailure X)))/(ε/2))
  refine ⟨P,hp,fun h => ?_⟩
  obtain ⟨l,⟨u,v,hu⟩,hl⟩ := (h.and_eventually (eventually_ge_atTop (M+1))).exists
  have hn : 0 < l := by omega
  have hl' : (M:ℝ) ≤ l := by exact_mod_cast (by omega : M ≤ l)
  have hq := (div_le_iff₀ (half_pos he)).mp (hM.le.trans hl')
  have hN := hp.trans (Nat.le_mul_of_pos_right P hn)
  have hmul : D * (l:ℝ)^2 / ((P*l:ℕ):ℝ) ≤ l*(ε/2) := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < P*l) : 0 < ((P*l:ℕ):ℝ))]
    push_cast
    exact (mul_le_mul_of_nonneg_right hp' (sq_nonneg (l:ℝ))).trans_eq (by ring)
  exact hD l _ hn hN u v (by linarith only [hq,hmul,hu])

end QuantumCommon
