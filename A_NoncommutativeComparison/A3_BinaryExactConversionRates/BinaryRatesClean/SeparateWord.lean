import TraceList

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
set_option maxHeartbeats 1600000

variable {L : Type} {g : Packet L → ℝ} {v : L → ℝ}

theorem separate_entry [Fintype L] (r : Ordinary v g) (X Y : Packet L)
    {α : Type} [Fintype α] [DecidableEq α] (x y : α → X.D ⊕ Y.D) (i : α)
    (h : (x i).isLeft ≠ (y i).isLeft) :
    matrixOf r (words (X.sum Y) α) x y = 0 := by
  let Z := words (X.sum Y) α
  let w : (α → X.D ⊕ Y.D) → ℂ := fun u => if (u i).isLeft then 1 else 0
  have comm : Links Z Z (diagonal w) := by
    intro j
    let A : Sq (α → X.D ⊕ Y.D) := Z.val j
    change diagonal w * A = A * diagonal w
    ext u z : 1
    rw [diagonal_mul, mul_diagonal]
    by_cases e : (u i).isLeft = (z i).isLeft
    · simp [w, e, mul_comm]
    · have zero : A u z = 0 := by
        change (∏ a, (X.sum Y).val j (u a) (z a)) = 0
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases hu : u i <;> cases hz : z i <;> simp [hu, hz, Packet.sum] at e ⊢
      rw [zero, mul_zero, zero_mul]
  let M : Sq (α → X.D ⊕ Y.D) := matrixOf r Z
  have c : M * diagonal w = diagonal w * M := (represents r Z).natural (represents r Z) comm
  have entry := congrArg (fun A : Sq (α → X.D ⊕ Y.D) => A x y) c
  change M x y = 0
  change (M * diagonal w) x y = (diagonal w * M) x y at entry
  rw [mul_diagonal, diagonal_mul] at entry
  cases hx : (x i).isLeft <;> cases hy : (y i).isLeft <;>
    simp [w, hx, hy] at h entry
  · exact entry
  · exact entry.symm

end TraceStates

#print axioms TraceStates.separate_entry
