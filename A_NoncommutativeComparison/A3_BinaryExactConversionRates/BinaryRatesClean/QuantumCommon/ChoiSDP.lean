import QuantumCommon.PerfectBridge

/-! A finite comparison can be written with one unknown positive matrix.
The normalisation equations and all row equations use the same block
coordinates. The complex coefficients in the row equations are not
conjugated. -/

namespace QuantumCommon
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Contract the two input indices with the entries of the input matrix. -/
def linearOfChoi (G : QCert.Sq (I × J)) : QCert.Sq I →ₗ[ℂ] QCert.Sq J where
  toFun A := Matrix.of fun i j => ∑ a : I, ∑ b : I, A a b * G (a,i) (b,j)
  map_add' := by
    intro A B
    ext i j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro z A
    ext i j
    simp [mul_assoc, Finset.mul_sum]

omit [Fintype J] [DecidableEq J] in
theorem choi_of_linearOfChoi (G : QCert.Sq (I × J)) :
    choiOnPairs (linearOfChoi G) = G := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [choiOnPairs, linearOfChoi, Matrix.single_apply, ite_and, ite_mul]

omit [Fintype J] [DecidableEq J] in
theorem linearOfChoi_of_choi (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J) :
    linearOfChoi (choiOnPairs T) = T := by
  have he (A : QCert.Sq I) :
      (∑ a : I, ∑ b : I, (A a b) • Matrix.single a b (1 : ℂ)) = A := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  apply LinearMap.ext
  intro A
  ext i j
  have h := congrArg (fun M : QCert.Sq I => T M i j) (he A)
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

omit [DecidableEq J] in
theorem choi_trace_iff (G : QCert.Sq (I × J)) :
    (∀ A, (linearOfChoi G A).trace = A.trace) ↔
    ∀ a b : I, (∑ j : J, G (a,j) (b,j)) = if a = b then 1 else 0 := by
  constructor
  · intro h a b
    have hc := choi_of_linearOfChoi G
    have he (j : J) : G (a,j) (b,j) =
        linearOfChoi G (Matrix.single a b 1) j j :=
      congrArg (fun M => M (a,j) (b,j)) hc.symm
    simp_rw [he]
    change (linearOfChoi G (Matrix.single a b 1)).trace = _
    rw [h]
    simp [Matrix.trace, Matrix.single_apply, ite_and, eq_comm]
  · intro h A
    change (∑ j : J, ∑ a : I, ∑ b : I, A a b * G (a,j) (b,j)) = ∑ a : I, A a a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h, mul_ite]

/-- For finite row index this is a semidefinite feasibility problem with
one matrix variable, partial trace fixed to the identity, and linear
output constraints. The equivalence also holds for an arbitrary row index. -/
theorem exact_iff_choi_sdp (X : τ → QCert.Sq I) (Y : τ → QCert.Sq J) :
    Exact X Y ↔ ∃ G : QCert.Sq (I × J), G.PosSemidef ∧
      (∀ a b : I, (∑ j : J, G (a,j) (b,j)) = if a = b then 1 else 0) ∧
      ∀ (t : τ) (i j : J), (∑ a : I, ∑ b : I, X t a b * G (a,i) (b,j)) = Y t i j := by
  rw [exact_iff_choi_rows]
  constructor
  · rintro ⟨T, ht, hc, hout⟩
    refine ⟨choiOnPairs T, hc, (choi_trace_iff _).mp ?_, ?_⟩
    · rw [linearOfChoi_of_choi]
      exact ht
    · intro t i j
      change linearOfChoi (choiOnPairs T) (X t) i j = _
      rw [linearOfChoi_of_choi, hout]
  · rintro ⟨G, hc, ht, hout⟩
    refine ⟨linearOfChoi G, (choi_trace_iff G).mpr ht, ?_, ?_⟩
    · rw [choi_of_linearOfChoi]
      exact hc
    · intro t
      ext i j
      exact hout t i j

end
end QuantumCommon
