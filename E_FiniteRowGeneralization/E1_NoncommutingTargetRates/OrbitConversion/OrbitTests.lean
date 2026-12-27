import BlockOrbit
import ChoiAlternative

/-! Pair counts for invariant multipliers and a Gram test for their Choi obstruction. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory StateMixtures
open scoped MatrixOrder ComplexOrder Kronecker

section Words
variable {L I : Type} [Fintype L] [Fintype I] [DecidableEq I]

theorem word_sum_entry (z : (I × I → Fin (Fintype.card L + 1)) → ℂ) (x y : L → I) :
    (∑ l, z l • indicatorBasis pairCounts l : Sq (L → I)) x y = z (pairCounts x y) := by
  rw [Matrix.sum_apply]
  simp [indicatorBasis, Matrix.smul_apply]

theorem word_sum_invariant (z : (I × I → Fin (Fintype.card L + 1)) → ℂ) :
    Invariant (wordsAction L I) (∑ l, z l • indicatorBasis pairCounts l) := by
  intro g
  ext x y : 1
  rw [submatrix_apply, word_sum_entry, word_sum_entry]
  exact congrArg z (pairCounts_comp_perm g.symm x y)

theorem word_coordinates (D : Sq (L → I)) :
    Invariant (wordsAction L I) D ↔
      ∃ z : (I × I → Fin (Fintype.card L + 1)) → ℂ,
        D = ∑ l, z l • indicatorBasis pairCounts l := by
  constructor
  · exact indicator_span _ _ (fun x y u v e => pairCounts_perm x y u v e) D
  · rintro ⟨z,rfl⟩
    exact word_sum_invariant z

end Words

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]

def OrbitObstruction (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ)
    (D : Sq (Fin n → I)) (H : ι → Sq (Fin m → J)) : Prop :=
  D.IsHermitian ∧ (∀ i, (H i).IsHermitian) ∧
  (orbitGram (indicatorBasis blockCounts)
    (D ⊗ₖ (1 : Sq (Fin m → J)) + ∑ i, (tensorPowerMat (X i) n)ᵀ ⊗ₖ H i)).PosSemidef ∧
  D.trace.re + ∑ i, (H i * tensorPowerMat (Y i) m).trace.re < 0

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem orbit_test_invariant (X : ι → Sq I) (n m : ℕ)
    (D : Sq (Fin n → I)) (H : ι → Sq (Fin m → J))
    (hd : Invariant (wordsAction (Fin n) I) D)
    (hh : ∀ i, Invariant (wordsAction (Fin m) J) (H i)) :
    Invariant (blockAction (Fin n) I (Fin m) J)
      (D ⊗ₖ (1 : Sq (Fin m → J)) + ∑ i, (tensorPowerMat (X i) n)ᵀ ⊗ₖ H i) := by
  rintro ⟨p,q⟩
  let e := wordsAction (Fin n) I p
  let f := wordsAction (Fin m) J q
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  have d : D (e x) (e y) = D x y := congrArg (fun A => A x y) (hd p)
  have h (i : ι) : H i (f u) (f v) = H i u v := congrArg (fun A => A u v) (hh i q)
  have t (i : ι) : tensorPowerMat (X i) n (e y) (e x) = tensorPowerMat (X i) n y x :=
    congrArg (fun A => A y x) (word_symmetry (X i) n p)
  simp only [submatrix_apply, Matrix.add_apply, Matrix.sum_apply, kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  change D (e x) (e y) * (if f u = f v then 1 else 0) +
    (∑ i, tensorPowerMat (X i) n (e y) (e x) * H i (f u) (f v)) = _
  simp only [d, h, t, f.injective.eq_iff]

theorem orbit_test_iff (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ)
    (D : Sq (Fin n → I)) (H : ι → Sq (Fin m → J))
    (hx : ∀ i, IsQuantumState (X i)) (hd : Invariant (wordsAction (Fin n) I) D)
    (hh : ∀ i, Invariant (wordsAction (Fin m) J) (H i)) :
    ChoiObstruction (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (Y i) m) D H ↔ OrbitObstruction X Y n m D H := by
  unfold ChoiObstruction OrbitObstruction
  refine and_congr_right fun hD => and_congr_right fun hH => and_congr ?_ Iff.rfl
  exact block_gram_iff (orbit_test_invariant X n m D H hd hh)
    (choi_test_hermitian (fun i => (tensorPowerMat_isQuantumState (hx i) n).1.isHermitian) hD hH)

end QuantumCommon
