import Example

namespace Anchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G T R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T]
  {X : R → Sq I} {Y : R → Sq J} {K : R → Sq G}
  {U : T → Matrix (J × G) (I × G) ℂ} {P : Sq I} {Q : Sq J}

open scoped Matrix.Norms.Frobenius

def mass {I : Type} [Fintype I] (P X : Sq I) : ℝ := (P * X * P).trace.re

/-- All four necessary conditions. For a group one may use its subtype as E. -/
theorem coherence {E : Type} [Fintype E] [Nonempty E]
    (o : R) (f : E → R) (hx : ∀ i, (X i).PosSemidef)
    (hp : KernelProj (X o) P) (hq : KernelProj (Y o) Q)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (eq : ∀ i, act U (X i ⊗ₖ K i) = Y i ⊗ₖ K i) :
    (∀ i j, X i = X j → Y i = Y j) ∧
    (∀ i, mass P (X i) = 0 → Y i * Q = 0) ∧
    ((∀ i, 0 < mass P (X (f i))) →
      (∀ i j, (mass P (X (f i)))⁻¹ • (P * X (f i) * P) =
              (mass P (X (f j)))⁻¹ • (P * X (f j) * P)) →
      (∀ i j, (mass P (X (f i)))⁻¹ • (Q * Y (f i) * Q) =
              (mass P (X (f j)))⁻¹ • (Q * Y (f j) * Q)) ∧
      ∀ z : E → ℂ, (∑ i, z i • (X (f i) * P)) = 0 → (∑ i, z i • (Y (f i) * Q)) = 0) := by
  refine ⟨fun i j h => repeated i j hx h hk ht hs eq, ?_, ?_⟩
  · intro i h
    have ps := (hx i).conjTranspose_mul_mul_same P
    rw [hp.1.eq] at ps
    have hz : P * X i * P = 0 := norm_le_zero_iff.mp ((psdBound ps).trans_eq h)
    exact zeroOuter o i hx hp hq (by rw [hz,trace_zero]) hk ht hs eq
  · intro pos group
    obtain ⟨k⟩ := ‹Nonempty E›
    let p := fun i => mass P (X (f i))
    let A := (p k)⁻¹ • (P * X (f k) * P)
    have g (i : E) : P * X (f i) * P = p i • A := by
      have t : (p i)⁻¹ • (P * X (f i) * P) = A := group i k
      rw [← t,smul_inv_smul₀ (pos i).ne']
    obtain ⟨⟨D,d⟩,rel⟩ := necessary o f p hx hp hq pos g hk ht hs eq
    refine ⟨fun i j => ?_,rel⟩
    rw [d,d,inv_smul_smul₀ (pos i).ne',inv_smul_smul₀ (pos j).ne']

end Anchor
