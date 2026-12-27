import ChoiAlternative
import BlockOrbit

/-! Averaging a separating trace test over simultaneous input and output
permutations preserves its positive matrix and its strict separation. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert StateMixtures
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι I J G : Type} [Group G]

def choiProdAction (p : G →* Equiv.Perm I) (q : G →* Equiv.Perm J) :
    G →* Equiv.Perm (I × J) where
  toFun g := Equiv.prodCongr (p g) (q g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

variable [Fintype G]

theorem choi_average_hermitian (p : G →* Equiv.Perm I) {D : Sq I} (hd : D.IsHermitian) :
    (average p D).IsHermitian := by
  simp only [IsHermitian,average,conjTranspose_smul,star_trivial,conjTranspose_sum,
    conjTranspose_submatrix,hd.eq]

variable [Fintype ι] [DecidableEq J] {X : ι → Sq I} {Y : ι → Sq J}
    {D : Sq I} {H : ι → Sq J}

theorem choi_test_average (p : G →* Equiv.Perm I) (q : G →* Equiv.Perm J)
    (hx : ∀ i, Invariant p (X i)) (D : Sq I) (H : ι → Sq J) :
    average (choiProdAction p q) (D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i) =
      average p D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ average q (H i) := by
  ext ⟨a,j⟩ ⟨b,k⟩ : 1
  have point (g : G) (x : I × J) : choiProdAction p q g x = (p g x.1,q g x.2) := rfl
  have ex (g : G) (i : ι) : X i (p g b) (p g a) = X i b a :=
    congrArg (fun A => A b a) (hx i g)
  have ej (g : G) : (1 : Sq J) (q g j) (q g k) = (1 : Sq J) j k := by
    simp only [Matrix.one_apply,(q g).injective.eq_iff]
  simp only [average,Matrix.smul_apply,Matrix.sum_apply,submatrix_apply,Matrix.add_apply,
    kronecker_apply,transpose_apply,point,ex,ej,Finset.sum_add_distrib,smul_add,
    smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,← Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset ι))]

variable [Fintype I] [DecidableEq I] [Fintype J]

theorem choi_obstruction_average (p : G →* Equiv.Perm I) (q : G →* Equiv.Perm J)
    (hx : ∀ i, Invariant p (X i)) (hy : ∀ i, Invariant q (Y i))
    (v : ChoiObstruction X Y D H) :
    ChoiObstruction X Y (average p D) (fun i => average q (H i)) := by
  obtain ⟨hd,hh,hp,hn⟩ := v
  refine ⟨choi_average_hermitian p hd,fun i => choi_average_hermitian q (hh i),?_,?_⟩
  · rw [← choi_test_average p q hx]
    exact average_positive _ hp
  · have hid : Invariant p (1 : Sq I) := fun g => submatrix_one_equiv (p g)
    have d := trace_average p hid D
    rw [Matrix.one_mul,Matrix.one_mul] at d
    have e (i : ι) : (average q (H i) * Y i).trace = (H i * Y i).trace := by
      rw [Matrix.trace_mul_comm,trace_average q (hy i),Matrix.trace_mul_comm]
    simpa only [d,e] using hn

end QuantumCommon
