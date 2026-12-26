import BranchChannel
import RemainderBound

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D] [DecidableEq D] {X Y K L : Sq D} {s u : ℝ}

theorem branch_pos (hk : Kᴴ*K + Lᴴ*L = 1) (hx : X.PosDef)
    (h : (Y*K)ᴴ*(Y*K) ≤ Xᴴ*X) (hs : 0 < s) (hu : s < 1) (hp : 0 < u) :
    ∃ z : ℝ, 0 < z ∧ Full (SingleSign.contractChannel K L hk) X
      (fromBlocks (exp (-s*u/2) • Y) 0 0 (z • (1:Sq D))) s 0 := by
  obtain ⟨z,hz,le⟩ := remainder_scaled hx h hs hu hp L
  refine ⟨z,hz,(branch_test_iff hk hu _ _ _).mpr ?_⟩
  intro I fi di T ht
  exact ⟨fun _ => le I T ht,fun hn => False.elim (hs.not_ge hn.le)⟩

theorem branch_neg (hk : Kᴴ*K + Lᴴ*L = 1) (h : Xᴴ*X ≤ (Y*K)ᴴ*(Y*K))
    (hs : s < 0) (Z : Sq D) : Full (SingleSign.contractChannel K L hk) X (fromBlocks Y 0 0 Z) s 0 := by
  have hu := hs.trans zero_lt_one
  apply (branch_test_iff hk hu _ _ _).mpr
  intro I fi di T ht
  exact ⟨fun hp => False.elim (hp.not_ge hs.le),fun _ =>
    (statistic_le_gram h hu ht).trans (le_add_of_nonneg_right (statistic_nonneg ht s (Z*L)))⟩

end CongruentForms
#print axioms CongruentForms.branch_pos
#print axioms CongruentForms.branch_neg
