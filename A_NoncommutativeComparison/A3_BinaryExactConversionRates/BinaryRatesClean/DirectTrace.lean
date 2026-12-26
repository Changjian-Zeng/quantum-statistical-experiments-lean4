import DirectWord
import PureSum
import SeparateWord

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv BlockDiagMemory
variable [Fintype L]

theorem read_entries (r : Ordinary v g) (X : Packet L)
    {α : Type} [Fintype α] [DecidableEq α] (π : Perm α) :
    evaluate r (words X α) (slotRep X α π) =
      ∑ x : α → X.D, matrixOf r (words X α) (x ∘ π) x := by
  rw [evaluate, Matrix.trace_mul_comm]
  let M : Sq (α → X.D) := matrixOf r (words X α)
  change (permute (slotPerm X π) * M).trace = _
  rw [permute_mul]
  rfl

theorem direct_cycle (r : Ordinary v g) (X Y : Packet L) (k : ℕ) :
    let π := pathSwap (List.finRange k)
    evaluate r (words (X.sum Y) (Option (Fin k))) (slotRep (X.sum Y) _ π) =
      evaluate r (words X (Option (Fin k))) (slotRep X _ π) +
        evaluate r (words Y (Option (Fin k))) (slotRep Y _ π) := by
  let α := Option (Fin k)
  let π := pathSwap (List.finRange k)
  let F := fun x : α → X.D ⊕ Y.D => matrixOf r (words (X.sum Y) α) (x ∘ π) x
  have h (x : α → X.D ⊕ Y.D) (diff : ∃ i j, (x i).isLeft ≠ (x j).isLeft) : F x = 0 := by
    by_contra ne
    have fix : (fun i => (x i).isLeft) ∘ π = (fun i => (x i).isLeft) := by
      funext i
      exact of_not_not (fun bad => ne (separate_entry r X Y (x ∘ π) x i bad))
    obtain ⟨i,j,a⟩ := diff
    have e := path_constant k _ fix
    exact a ((congrFun e i).trans (congrFun e j).symm)
  dsimp only
  rw [read_entries,read_entries,read_entries]
  refine (pure_sum F h).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun x _ => direct_left r X Y (x ∘ π) x
  · exact Finset.sum_congr rfl fun y _ => direct_right r X Y (y ∘ π) y

theorem Matches.sum {r : Ordinary v g} {x : X.D → ℝ} {y : Y.D → ℝ} {z : (X.sum Y).D → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) (pz : ∀ i, 0 < z i)
    (hx : Matches r X x) (hy : Matches r Y y) (hz : Matches r (X.sum Y) z) :
    ∃ e : (X.sum Y).D ≃ X.D ⊕ Y.D, ∀ i, z i = Sum.elim x y (e i) := by
  apply powers_unique (D:=X.D ⊕ Y.D) (x:=z) (y:=Sum.elim x y) pz
    (by rintro (i|j); exact px i; exact py j)
  intro n
  refine Eq.trans (hz.powers n).symm ?_
  rw [direct_cycle,hx.powers,hy.powers,Fintype.sum_sum_type]
  rfl

end TraceStates
#print axioms TraceStates.read_entries
#print axioms TraceStates.direct_cycle
#print axioms TraceStates.Matches.sum
