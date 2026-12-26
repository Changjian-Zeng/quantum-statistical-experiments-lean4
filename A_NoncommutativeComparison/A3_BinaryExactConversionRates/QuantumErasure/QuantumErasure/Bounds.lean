import QuantumErasure.Overlap
import QuantumErasure.FidelityBound

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Tensorized fidelity obstruction for arbitrary density operators. -/
theorem fidelity_obstruction {X Y : Matrix ι ι ℂ}
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (p q : ℝ) (n m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ToCopies (tensorPowerMat X n) (tensorPowerMat Y n) p q m) :
    rootFidelity X Y ^ (2*n) ≤ (p*q)^m := by
  have e := fidelity_bound (tensorPowerMat_isQuantumState hx n)
    (tensorPowerMat_isQuantumState hy n) _ _ (pow_nonneg hp m) (pow_le_one₀ hp hp')
    (pow_nonneg hq m) (pow_le_one₀ hq hq') ((copies_iff _ _ _ _ _ hp hp' hq hq').mp h)
  rw [fidelity_power X Y hx.1 hy.1, ← pow_mul, Nat.mul_comm n 2, ← mul_pow] at e
  exact e

/-- Q21, control note 8, equation (2). Three simultaneous necessary
conditions for an ordinary finite block, with no catalyst. -/
theorem formula_two (J : Matrix ι α ℂ) (K : Matrix ι β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ) (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1)
    (ha : IsFaithfulState a) (hb : IsFaithfulState b)
    (p q : ℝ) (n m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ToCopies (tensorPowerMat (J * a * Jᴴ) n) (tensorPowerMat (K * b * Kᴴ) n) p q m) :
    let C := Jᴴ * K
    (a * (C * Cᴴ)).trace.re ^ n ≤ p^m ∧
    (b * (Cᴴ * C)).trace.re ^ n ≤ q^m ∧
    overlap a b C ^ (2*n) ≤ (p*q)^m := by
  obtain ⟨h0,h1⟩ := support_bounds J K a b hj hk ha hb p q n m hp hp' hq hq' h
  have hf := fidelity_obstruction (frame_state J a hj ha) (frame_state K b hk hb)
    p q n m hp hp' hq hq' h
  rw [fidelity_in_frames J K a b hj ha.1.posSemidef hb.1.posSemidef] at hf
  exact ⟨h0,h1,hf⟩

end QuantumErasure
