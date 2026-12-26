import QuantumCommon.WeightCollision
import QuantumCommon.PolarBinary
import QuantumCommon.OrbitPhysicalClassical

/-! The precise orthogonality boundary for a rank-one instrument on a qubit pair. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {D : Fin 2 → Matrix α α ℂ}

private theorem qubit_no_single_rank (h0 : (X 0).PosDef) (h1 : (X 1).PosSemidef)
    (hne : X 0 * X 1 ≠ X 1 * X 0) : ¬ RankExact 1 X X := by
  intro h
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun x _ => x, fun f => f 0, fun _ => rfl,
      fun f => funext fun j => congrArg f (Subsingleton.elim 0 j)⟩
  have he (i) : reindex e e (X i) = tensorPowerMat (X i) 1 := by
    ext x y
    simp [e, reindex_apply, tensorPowerMat_apply]
  have hh := (rankExact_reindex e X).mp h
  simp only [he] at hh
  have := qubit_power_rank_lower X 0 1 h0 h1 hne hh
  omega

/-- A noncommuting qubit pair with a faithful first row admits a joint
rank-one instrument precisely when the auxiliary distinguishes its two rows. -/
theorem qubit_joint_rank_one_iff (h0 : (X 0).PosDef) (h1 : (X 1).PosSemidef)
    (hne : X 0 * X 1 ≠ X 1 * X 0) (hd : ∀ i, (D i).PosSemidef) :
    RankExact 1 (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔ D 0 * D 1 = 0 := by
  have hx : ∀ i, (X i).PosSemidef := Fin.forall_fin_two.mpr ⟨h0.posSemidef,h1⟩
  constructor
  · intro h
    by_contra hn
    exact qubit_no_single_rank h0 h1 hne ((memory_rank_iff _ _ _).mp
      (binary_cancel_finite hx hd hn ((memory_rank_iff _ _ _).mpr h)))
  · intro hz
    have hz' : D 1 * D 0 = 0 := by
      simpa only [conjTranspose_mul, (hd 0).isHermitian.eq, (hd 1).isHermitian.eq,
        conjTranspose_zero] using congrArg Matrix.conjTranspose hz
    apply rankExact_commuting_pair _ (fun i => ((hx i).kronecker (hd i)).isHermitian)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hz, hz']
    ext x y
    simp

/-- Two orthogonal pure flags suffice for a concrete faithful, noncommuting
pair of density operators that no rank-one instrument can preserve alone. -/
theorem orthogonal_flags_rank_separation :
    (∀ i, (twoPair i).PosDef ∧ (twoPair i).trace = 1) ∧
    twoPair 0 * twoPair 1 ≠ twoPair 1 * twoPair 0 ∧ ¬ RankExact 1 twoPair twoPair ∧
    ∃ D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, IsQuantumState (D i)) ∧ D 0 * D 1 = 0 ∧
      RankExact 1 (fun i => twoPair i ⊗ₖ D i) (fun i => twoPair i ⊗ₖ D i) := by
  have hp := twoPair_spec.1
  let D := fun i : Fin 2 => diagonal (fun j : Fin 2 => if j = i then (1 : ℂ) else 0)
  have hd (i) : (D i).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    change (0 : ℂ) ≤ if j = i then 1 else 0
    split <;> simp
  have hz : D 0 * D 1 = 0 := by
    unfold D
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> simp [diagonal_apply]
  exact ⟨fun i => ⟨hp i, twoPair_spec.2.1 i⟩, twoPair_noncommuting,
    qubit_no_single_rank (hp 0) (hp 1).posSemidef twoPair_noncommuting,
    D, fun i => ⟨hd i, by simp [D, trace_diagonal]⟩, hz,
    (qubit_joint_rank_one_iff (hp 0) (hp 1).posSemidef twoPair_noncommuting hd).mpr hz⟩

end QuantumCommon
