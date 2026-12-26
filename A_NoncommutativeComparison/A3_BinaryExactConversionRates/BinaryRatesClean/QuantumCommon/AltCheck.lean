import QuantumCommon.AltAugment
import QuantumCommon.AltSum
import QuantumCommon.AltSepStrict

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def altCheck (u : WinFace X) (v : WinFace Y) (c : ℝ) {T : Finset ℚ}
    (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ) : Sq (u.W × v.W) :=
  altSlack (altAugment u v (altSum u v c q z) w) (Fintype.card u.W) 0

/-- An entirely rational witness for the choice of tests and multipliers.
    The matrix being checked may still contain real spectral data. -/
def AltFails (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) : Prop :=
  ∃ m : ℕ, m ≤ altDim u.W v.W ∧ ∃ (q : Fin m → T) (z : Fin m → u.W → ℚ × ℚ)
    (w : AltRow u.W v.W → ℚ), (altCheck u v c q z w).PosDef

theorem altFails_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) :
    AltFails u v c T ↔ ∀ C, ¬ WinSDP u v c T C := by
  rw [altSum_iff hx hy u v c T]
  have hd : 0 < (Fintype.card u.W : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨m,hm,q,z,w,h⟩
    refine ⟨m,hm,q,z,fun C hC => ?_⟩
    have he := altSlack_strict (altAugment_line u v _ (altSum_line u v c q z) w) hd h C
      ((altDomain_slice u v C).mp hC).1
    rwa [altAugment_on u v _ w hC] at he
  · rintro ⟨m,hm,q,z,h⟩
    obtain ⟨w,ε,hε,hp⟩ := (altAugment_iff u v _ (altSum_continuous u v c q z)
      (altSum_line u v c q z)).mp h
    exact ⟨m,hm,q,z,w,altSlack_posDef hd (by exact_mod_cast hε : 0 < (ε : ℝ)) hp⟩

theorem altFails_global (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (¬ ∃ Ψ, WinMeets u v Ψ c) ↔ ∃ N : ℕ, 2 ≤ N ∧ AltFails u v c (winNetNat N) := by
  simp only [winSDP_obstruction hx hy u v hc,altFails_iff hx hy u v c]

end QuantumCommon
