import NxSelectBase
import NxAlpha

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}

structure HighPair (P : Sq D) (V : T → Sq D) : Prop where
  star : Pᴴ = P
  idem : P * P = P
  rows : ∀ i, (V i)ᴴ = V i
  square : ∀ i, V i * V i = V i
  common : ∀ i, V i * P = P

omit [DecidableEq D] in
theorem HighPair.back (w : HighPair P V) (i : T) : P * V i = P := by
  simpa only [conjTranspose_mul,w.star,w.rows] using
    congrArg Matrix.conjTranspose (w.common i)

omit [DecidableEq D] in
theorem HighPair.test_star (w : HighPair P V) (i : T) :
    (V i-P)ᴴ = V i-P := by rw [conjTranspose_sub,w.star,w.rows]

omit [DecidableEq D] in
theorem HighPair.test_square (w : HighPair P V) (i : T) :
    (V i-P)*(V i-P) = V i-P := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,w.square,w.common,w.back,w.idem,
    sub_self,sub_zero]

theorem HighPair.test_hit (w : HighPair P V) (i : T) :
    (V i-P)*(1-P)*V i = (1-P)*V i := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul _ _ P,w.common,w.idem,sub_self,sub_zero,
    Matrix.sub_mul,w.square,Matrix.sub_mul,Matrix.one_mul]

theorem HighPair.gap [Fintype T] [Nonempty T] (w : HighPair P V)
    (hi : ∀ x, (∀ i, V i *ᵥ x = x) → P *ᵥ x = x) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ • (1:Sq D) ≤ ExclusionMean (fun i => V i-P) := by
  apply exclusion_gap _ w.test_star w.test_square
  intro x hx
  have hv (i : T) : V i *ᵥ x = x := by
    calc
      _ = V i *ᵥ (V i-P) *ᵥ x := by rw [hx]
      _ = x := by rw [Matrix.mulVec_mulVec,Matrix.mul_sub,w.square,w.common,hx]
  obtain ⟨i⟩ := ‹Nonempty T›
  exact (hx i).symm.trans (by rw [Matrix.sub_mulVec,hv,hi _ hv,sub_self])

def HighChild (V : T → Sq D) (n l g : ℕ) : Prop :=
  ∀ a : T, ∃ W : CPTPMap (Fin n → D) (Fin n → D),
    (∀ k, W.kraus k ∈ degreeSpace D n g) ∧
    ∀ k i, i ≠ a → Tens n (V i) * W.kraus k * RareProj (V i) n l =
      W.kraus k * RareProj (V i) n l

end NoncommutingTargetRates
