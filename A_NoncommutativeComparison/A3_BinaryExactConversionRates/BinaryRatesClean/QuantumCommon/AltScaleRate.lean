import QuantumCommon.AltRate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


open Real Filter Topology
variable {a b : ℕ} {z : ℝ}

/-- A finite rational grid suffices to certify a rate when its quantitative
    error and the anchor dimensions fit inside the specified margin. -/
theorem altRate_finite (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ l N : ℕ, 0 < l → 2 ≤ N →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) (a*l)))
        (v : WinFace (fun i => tensorPowerMat (Y i) (b*l))),
        log 16 + log (altCut u v (winNetNat N)) + D * l^2 / N +
          log (Fintype.card (u.W × v.W)) + (-log (binFailure X)) ≤
          l * ((-log (binFailure X)) * (b/z-a)) →
        EventuallyFloor (plainBlocks X Y) z := by
  obtain ⟨L,_,hL⟩ := altQuadSpeed_power hx hy
  refine ⟨32 * exp 1 * (L*(a+b))^2,by positivity,?_⟩
  intro l N hl hn u v h
  have h₁ : a*l ≤ (a+b)*l := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h₂ : b*l ≤ (a+b)*l := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have he := (hL _ _ _ h₁ h₂ u v N hn).2
  push_cast at he
  rw [show 32 * exp 1 * (L * (((a:ℝ)+b) * l))^2 =
    32 * exp 1 * (L*((a:ℝ)+b))^2 * l^2 by ring] at he
  have hr := fun i => tensorPowerMat_isQuantumState (hx i) (a*l)
  have ht := fun i => tensorPowerMat_isQuantumState (hy i) (b*l)
  obtain ⟨hp,_,hf⟩ := altOpt_spec hr ht u v
  obtain ⟨Ψ,hΨ⟩ := (hf _ hp).mpr le_rfl
  refine winVia_rate (b := b) hx hy hs ha hz hl hr ht (exact_id _) (exact_id _)
    u v Ψ hΨ ?_
  have hh := altRank_log (choiOnPairs Ψ.toLinearMap)
  linarith only [he,h,hh]

end QuantumCommon
