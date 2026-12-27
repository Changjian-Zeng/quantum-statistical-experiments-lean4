import ObstructionAverage
import OrbitTests

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory StateMixtures
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]
  {X : ι → Sq I} {Y : ι → Sq J}

def wordMatrix (n : ℕ) (z : (I × I → Fin (Fintype.card (Fin n)+1)) → ℂ) : Sq (Fin n → I) :=
  ∑ l, z l • indicatorBasis pairCounts l

def rejectedBlocks (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) : Prop :=
  ∃ (z : (I × I → Fin (Fintype.card (Fin n)+1)) → ℂ)
    (w : ι → (J × J → Fin (Fintype.card (Fin m)+1)) → ℂ),
    OrbitObstruction X Y n m (wordMatrix n z) (fun i => wordMatrix m (w i))

/-- A pair-count certificate of impossibility exists whenever there is
no channel. Only one multiplier per row is needed in the output space. -/
theorem failed_iff_rejected [Nonempty I] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (n m : ℕ) :
    ¬ plainBlocks X Y n m ↔ rejectedBlocks X Y n m := by
  constructor
  · intro he
    obtain ⟨D,H,v⟩ := choi_obstruction
      (fun i => (tensorPowerMat_isQuantumState (hx i) n).1.isHermitian)
      (fun i => (tensorPowerMat_isQuantumState (hy i) m).1.isHermitian) he
    let G := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)
    let p : G →* Equiv.Perm (Fin n → I) :=
      (wordsAction (Fin n) I).comp (MonoidHom.fst _ _)
    let q : G →* Equiv.Perm (Fin m → J) :=
      (wordsAction (Fin m) J).comp (MonoidHom.snd _ _)
    have e := choi_obstruction_average p q
      (fun i g => word_symmetry (X i) n g.1) (fun i g => word_symmetry (Y i) m g.2) v
    have hd : Invariant (wordsAction (Fin n) I) (average p D) :=
      fun g => average_invariant p D (g,1)
    have hh (i : ι) : Invariant (wordsAction (Fin m) J) (average q (H i)) :=
      fun g => average_invariant q (H i) (1,g)
    obtain ⟨z,hz⟩ := (word_coordinates _).mp hd
    choose w hw using fun i => (word_coordinates _).mp (hh i)
    have t := (orbit_test_iff X Y n m _ _ hx hd hh).mp e
    rw [hz,show (fun i => average q (H i)) = (fun i => wordMatrix m (w i)) from funext hw] at t
    exact ⟨z,w,t⟩
  rintro ⟨z,w,v⟩
  exact obstruction_excludes ((orbit_test_iff X Y n m _ _ hx
    (word_sum_invariant z) (fun i => word_sum_invariant (w i))).mpr v)

end QuantumCommon
