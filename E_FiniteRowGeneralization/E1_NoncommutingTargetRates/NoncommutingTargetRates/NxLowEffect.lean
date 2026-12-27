import NxLowRare
import LocalPolynomialInterpolation

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
open LocalPolynomialInterpolation

theorem low_slide (u : U) (S : Sx) (z : S → Q) (A : ∀ n, Sq (Fin n → U ⊕ Q))
    (ha : ∀ t : Sx, (localTerm A t)ᴴ = localTerm A t)
    (hq : ∀ t : Sx, localTerm A t * OccupQ P t = localTerm A t)
    (L : Sq W)
    (he : Lᴴ * L - 1 = ∑ t : Sx with 0 < t.card ∧ t.card ≤ g, localTerm A t)
    (hs : S.card < K/3) :
    (L * LowPick u S z)ᴴ * (L * LowPick u S z) =
      SelectMain K g (fun x => localTerm A x.2) S * ((LowPick u S z)ᴴ * LowPick u S z) := by
  let B := LowPick u S z
  have hh (t : Sx) (ht : Disjoint S t) :
      Bᴴ * localTerm A t = localTerm A t * Bᴴ := by
    have hv : localTerm A t * B = B * localTerm A t :=
      low_disjoint ht (fun j => PullLetter u (z j)) _
    have := congrArg Matrix.conjTranspose hv
    rwa [conjTranspose_mul,conjTranspose_mul,ha] at this
  have ho (t : Sx) (ht : ¬ Disjoint S t) : localTerm A t * B = 0 := by
    rw [← hq t,Matrix.mul_assoc,show OccupQ P t * B = 0 from low_overlap u ht z,
      Matrix.mul_zero]
  rw [select_main_eq K g (localTerm A) S hs,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Lᴴ L,sub_eq_iff_eq_add.mp he,
    Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,add_comm]
  congr 1
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul]
  let s := univ.filter (fun t : Sx => 0 < t.card ∧ t.card ≤ g)
  have heq : univ.filter (fun t : Sx => Disjoint S t ∧ 1 ≤ t.card ∧ t.card ≤ g) =
      s.filter (Disjoint S) := by
    ext t
    simp [s, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,and_comm]
  rw [heq]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split
  · rename_i ht
    change Bᴴ * localTerm A t * B = localTerm A t * (Bᴴ * B)
    rw [hh t ht,Matrix.mul_assoc]
  · rename_i ht
    change Bᴴ * localTerm A t * B = 0
    rw [Matrix.mul_assoc,ho t ht,Matrix.mul_zero]

end NoncommutingTargetRates
