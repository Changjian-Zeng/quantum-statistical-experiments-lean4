import NxIndUpper

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

omit [DecidableEq D] in
theorem ind_proj_star (Y : T → Sq D) (i : T) :
    (ScheduleProj Y i)ᴴ = ScheduleProj Y i :=
  (ortho_spec (LinearMap.range (Y i).mulVecLin)).1

omit [DecidableEq D] in
theorem ind_proj_square (Y : T → Sq D) (i : T) :
    ScheduleProj Y i * ScheduleProj Y i = ScheduleProj Y i :=
  (ortho_spec (LinearMap.range (Y i).mulVecLin)).2.1

omit [DecidableEq D] in
theorem ind_proj_ne (hy : ∀ i, IsQuantumState (Y i)) (i : T) :
    ScheduleProj Y i ≠ 0 := by
  intro hz
  have hf : ScheduleProj Y i * Y i = Y i := range_fix _
  rw [hz,Matrix.zero_mul] at hf
  have ht := (hy i).2
  rw [← hf,Matrix.trace_zero] at ht
  exact zero_ne_one ht

variable [Preorder T]

theorem ind_target_frame (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) (i : T) :
    ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
      (f : PathFrame D U Q), f.vᴴ * ScheduleProj Y i * f.v = FloorP U Q ∧
      let M := fun j : IndUp i => f.vᴴ * ScheduleProj Y j.val * f.v
      HighPair (FloorP U Q) M ∧ ∀ x, (∀ j, M j *ᵥ x = x) → FloorP U Q *ᵥ x = x :=
  ind_up_frame (ind_proj_star Y) (ind_proj_square Y) (schedule_sub ho) i (ind_proj_ne hy i)

end NoncommutingTargetRates
