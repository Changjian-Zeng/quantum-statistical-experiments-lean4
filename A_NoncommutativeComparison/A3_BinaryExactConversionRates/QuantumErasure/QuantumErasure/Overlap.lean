import QuantumErasure.Support
import QuantumErasure.Compression
import QuantumErasure.FidelityPower

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

private theorem sqrt_embed (J : Matrix ι α ℂ) (a : Matrix α α ℂ)
    (hj : Jᴴ * J = 1) (ha : a.PosSemidef) :
    CFC.sqrt (J * a * Jᴴ) = J * CFC.sqrt a * Jᴴ := by
  have hs := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg a)
  apply (CFC.sqrt_eq_iff _ _ (ha.mul_mul_conjTranspose_same J).nonneg
    (hs.mul_mul_conjTranspose_same J).nonneg).mpr
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Jᴴ J,
    hj, Matrix.mul_one, Matrix.mul_assoc J, CFC.sqrt_mul_sqrt_self a ha.nonneg]

omit [DecidableEq ι] in
theorem frame_state (J : Matrix ι α ℂ) (a : Matrix α α ℂ) (hj : Jᴴ * J = 1)
    (ha : IsFaithfulState a) : IsQuantumState (J * a * Jᴴ) :=
  ⟨ha.1.posSemidef.mul_mul_conjTranspose_same J, by
    rw [trace_mul_cycle, hj, Matrix.one_mul, ha.2]⟩

/-- Rectangular trace norm of the weighted overlap matrix. -/
def overlap (a : Matrix α α ℂ) (b : Matrix β β ℂ) (C : Matrix α β ℂ) : ℝ :=
  let D := CFC.sqrt a * C * CFC.sqrt b
  (CFC.sqrt (D * Dᴴ)).trace.re

theorem fidelity_in_frames (J : Matrix ι α ℂ) (K : Matrix ι β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ)
    (hj : Jᴴ * J = 1) (ha : a.PosSemidef) (hb : b.PosSemidef) :
    rootFidelity (J * a * Jᴴ) (K * b * Kᴴ) = overlap a b (Jᴴ * K) := by
  let D := CFC.sqrt a * (Jᴴ * K) * CFC.sqrt b
  have hd : (D * Dᴴ).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self Dᴴ
  have ha' : (CFC.sqrt a)ᴴ = CFC.sqrt a := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have e : J * CFC.sqrt a * Jᴴ * (K * b * Kᴴ) * (J * CFC.sqrt a * Jᴴ) =
      J * (D * Dᴴ) * Jᴴ := by
    unfold D
    rw [conjTranspose_mul, ← Matrix.mul_assoc _ (CFC.sqrt b)ᴴ, Matrix.mul_assoc _ (CFC.sqrt b) (CFC.sqrt b)ᴴ,
      prep_factor hb]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, ha', Matrix.mul_assoc]
  unfold rootFidelity
  rw [sqrt_embed J a hj ha, e, sqrt_embed J _ hj hd, trace_mul_cycle, hj, Matrix.one_mul]
  rfl

/-- The first two obstructions come from the same feasible pair of effects. -/
theorem support_bounds (J : Matrix ι α ℂ) (K : Matrix ι β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ) (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1)
    (ha : IsFaithfulState a) (hb : IsFaithfulState b)
    (p q : ℝ) (n m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ToCopies (tensorPowerMat (J * a * Jᴴ) n) (tensorPowerMat (K * b * Kᴴ) n) p q m) :
    let C := Jᴴ * K
    (a * (C * Cᴴ)).trace.re ^ n ≤ p^m ∧
    (b * (Cᴴ * C)).trace.re ^ n ≤ q^m := by
  obtain ⟨L,R,_,_,hl,hr,hg,h0,h1⟩ :=
    (formula_three J K a b hj hk ha hb p q n m hp hp' hq hq').mp h
  obtain ⟨s,t⟩ := compression_bound L R _ _ _
    (tensorPowerMat_posSemidef ha.1.posSemidef n)
    (tensorPowerMat_posSemidef hb.1.posSemidef n) hl hr hg
  let C := Jᴴ * K
  have hc : (C * Cᴴ).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self Cᴴ
  rw [rectPower_star, rectPower_mul, rectPower_square,
    weighted_power _ _ ha.1.posSemidef hc] at s
  rw [rectPower_star, rectPower_mul, rectPower_square,
    weighted_power _ _ hb.1.posSemidef (posSemidef_conjTranspose_mul_self C)] at t
  exact ⟨s.trans h0, t.trans h1⟩

end QuantumErasure
