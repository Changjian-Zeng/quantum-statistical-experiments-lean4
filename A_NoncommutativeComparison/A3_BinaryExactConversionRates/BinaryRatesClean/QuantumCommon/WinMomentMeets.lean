import QuantumCommon.WinMomentFace
import QuantumCommon.WinMomentJoint
import QuantumCommon.WinFaceTest

/-! Finite output guarantees from the original rows and one joint test. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 2000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- Choose L and M from the weak rows before the block lengths, frames,
    channel and moment scale. No preprocessing or decoding map is supplied. -/
theorem winMoment_meets (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) :
    ∃ L M : ℕ, ∀ (n m : ℕ) (u : WinFace (fun i => tensorPowerMat (X i) n))
      (v : WinFace (fun i => tensorPowerMat (Y i) m)) (Ψ : CPTPMap u.W v.W)
      (c : ℝ) (t : ℕ), WinMeets u v Ψ c → c ≤ 2^t →
      let N := max (L*n) (M*m)
      let q := binFailure X
      let e : ℝ := Fintype.card (u.W × v.W)
      let start := binFlagCount 2 q + 3 * (t+3+N)^3 * binFlagCount (3/2) q
      let repair := binFlagCount c q + binFlagCount e q + 4 * binFlagCount 2 q
      ∃ p : ℕ, 8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c ∧ p ≤ t+3 ∧
        (∀ k l : ℕ, start + (n+repair)*k ≤ l →
          Exact (fun i => tensorPowerMat (X i) l)
            (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ binPair (binLength (p+N)) i) ∧
          plainBlocks X Y l (m*k)) ∧
        ∀ l : ℕ, plainBlocks X Y l (m*((l-start)/(n+repair))) := by
  obtain ⟨L,M,hLM⟩ := winMoment_faces (X := X) (Y := Y) (hx 0).1 (hy 0).1
  refine ⟨L,M,?_⟩
  intro n m u v Ψ c t hm hc N q e start repair
  let w := winFace_joint hx hy u v Ψ hm
  have hw : w.width N := hLM n m u v
  obtain ⟨p,hl,hr,hp,h⟩ := winMoment_joint hx hy hu w hw hc
  refine ⟨p,hl,hr,hp,h,fun l => ?_⟩
  by_cases hs : start ≤ l
  · have he : start + (n+repair) * ((l-start)/(n+repair)) ≤ l := by
      have hh := Nat.mul_div_le (l-start) (n+repair)
      omega
    exact (h _ l he).2
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs), Nat.zero_div, mul_zero]
    exact (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)).empty _

end QuantumCommon
