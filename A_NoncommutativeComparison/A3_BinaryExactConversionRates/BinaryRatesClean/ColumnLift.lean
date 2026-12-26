import WordLift

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Equiv
variable [Fintype L]

theorem evaluate_column (r : Ordinary v g) {U : Matrix X.D Y.D ℂ}
    (t : Links X Y U) (i : Uᴴ * U = 1) (A : Sq Y.D) :
    evaluate r Y A = evaluate r X (U * A * Uᴴ) := by
  rw [evaluate,evaluate,← Matrix.mul_assoc,← Matrix.mul_assoc,
      (represents r X).natural (represents r Y) t,Matrix.mul_assoc U,
      Matrix.trace_mul_cycle U,i,Matrix.one_mul]

omit [Fintype L] in
theorem column_perm {T : Matrix X.D Y.D ℂ} {P : Sq X.D} (p : T * Tᴴ = P)
    (σ : Perm β) :
    (show Matrix (words X β).D (words Y β).D ℂ from wpow β T) * slotRep Y β σ *
      (show Matrix (words X β).D (words Y β).D ℂ from wpow β T)ᴴ =
        slotRep X β σ * (show Sq (words X β).D from wpow β P) := by
  let A : Sq (β → X.D) := slotRep X β σ
  let B : Sq (β → Y.D) := slotRep Y β σ
  have h : A * wpow β T = wpow β T * B := word_slot X Y T σ
  change wpow β T * B * (wpow β T)ᴴ = A * wpow β P
  rw [← h,Matrix.mul_assoc,wpow_star,← wpow_mul,p]

theorem lift_evaluate (r : Ordinary v g) {T : Matrix X.D Y.D ℂ} {P : Sq X.D}
    (t : Links X Y T) (i : Tᴴ * T = 1) (p : T * Tᴴ = P) (σ : Perm β) :
    evaluate r (words Y β) (slotRep Y β σ) =
    evaluate r (words X β) (slotRep X β σ * (show Sq (words X β).D from wpow β P)) := by
  rw [evaluate_column r (word_lift t β) (word_iso i β),column_perm (X:=X) (Y:=Y) p]

end ExteriorPowers
#print axioms ExteriorPowers.evaluate_column
#print axioms ExteriorPowers.column_perm
#print axioms ExteriorPowers.lift_evaluate
