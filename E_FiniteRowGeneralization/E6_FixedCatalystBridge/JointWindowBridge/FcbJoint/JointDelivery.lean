import JointBasis

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h d m n : ℕ}

def projector (U : Matrix ι ι ℂ) (j : ι) : Matrix ι ι ℂ := U * Matrix.single j j 1 * Uᴴ

theorem projector_commutes {U A : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    {z : ι → ℂ} (ha : A * U = U * diagonal z) (j : ι) :
    projector U j * A = A * projector U j := by
  have e : Uᴴ * A = diagonal z * Uᴴ := by
    calc
      Uᴴ * A = Uᴴ * (A * U) * Uᴴ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,hv,Matrix.mul_one]
      _ = _ := by rw [ha,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have f : Matrix.single j j (1 : ℂ) * diagonal z = diagonal z * Matrix.single j j 1 := by
    ext a b
    rw [mul_diagonal,diagonal_mul,single_apply]
    by_cases t : j = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := t
      simp
    · simp [t]
  rw [projector, Matrix.mul_assoc _ Uᴴ A,e,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
    ha,Matrix.mul_assoc U,← Matrix.mul_assoc (Matrix.single j j 1),f]
  simp only [Matrix.mul_assoc]

theorem projector_square {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (j : ι) :
    projector U j * projector U j = projector U j := by
  rw [projector, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U,
    hu,Matrix.mul_one,Matrix.mul_assoc U, single_mul_single_same,one_mul]

theorem projector_resolution {U : Matrix ι ι ℂ} (hv : U * Uᴴ = 1) :
    ∑ j, projector U j = 1 := by
  simp only [projector,← Matrix.sum_mul,← Matrix.mul_sum,sum_single_one,Matrix.mul_one,hv]

theorem projector_factor (U : Matrix ι ι ℂ) (j : ι) (m : ℕ) :
    ∃ (P : Matrix ι (Fin 0 → Fin (1*(m+1))) ℂ)
      (Q : Matrix (Fin 0 → Fin (1*(m+1))) ι ℂ), projector U j = P * Q := by
  let r : Fin 0 → Fin (1*(m+1)) := Fin.elim0
  refine ⟨U * Matrix.single j r (1 : ℂ), Matrix.single r j (1 : ℂ) * Uᴴ, ?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc U,single_mul_single_same,one_mul]
  rfl

variable {X : Fin h → Space d}

theorem joint_blocks (hf : ∀ i, IsFaithfulState (X i)) (comm : ∀ i j, Commute (X i) (X j))
    (m : ℕ) : Nonempty (OrderedBlocks X m 0 1) := by
  have hM (i) : (copies X m i).IsHermitian := tensorPowerMat_isHermitian (hf i).1.isHermitian _
  have hC (i j) : Commute (copies X m i) (copies X m j) := by
    change tensorPowerMat (X i) m * tensorPowerMat (X j) m =
      tensorPowerMat (X j) m * tensorPowerMat (X i) m
    rw [tensorPowerMat_mul, tensorPowerMat_mul, (comm i j).eq]
  obtain ⟨U,hu,hv,hdiag⟩ := joint_unitary hM hC
  let e := (Fintype.equivFin (Word d m)).symm
  refine ⟨⟨_,fun j => projector U (e j), (e.sum_comp (projector U)).trans
    (projector_resolution hv), ?_,fun _ => projector_square hu _, ?_,fun j =>
      projector_factor U (e j) m⟩⟩
  · intro j
    simp only [projector,conjTranspose_mul,conjTranspose_single,star_one,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  · intro i j
    obtain ⟨z,hz⟩ := hdiag i
    exact projector_commutes hu hv hz (e j)

theorem commuting_cost (hf : ∀ i, IsFaithfulState (X i)) (comm : ∀ i j, Commute (X i) (X j))
    (aux : Bool) (le : m ≤ n) : cost aux X n m = 1 := by
  obtain ⟨B⟩ := joint_blocks hf comm m
  have upper := ordered_upper aux hf le (show 0 < 1 by decide) B
  rw [pow_zero,pow_zero,one_mul] at upper
  exact Nat.le_antisymm upper (optimal aux hf le).1

theorem zero_cost_one (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) (he : exponent X a = 0)
    (aux : Bool) (le : m ≤ n) : cost aux X n m = 1 :=
  commuting_cost hf ((exponent_zero_iff hf a).mp he) aux le

end LieMemory
