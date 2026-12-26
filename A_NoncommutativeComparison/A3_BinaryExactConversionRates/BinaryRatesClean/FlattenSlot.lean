import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Equiv

def flatten (X : Packet L) (α β : Type) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Sq (words (words X α) β).D) :
    Sq (words X (β × α)).D :=
  A.submatrix (Equiv.curry β α X.D) (Equiv.curry β α X.D)

theorem flat_mul (X : Packet L) (A B : Sq (words (words X α) β).D) :
    flatten X α β (A * B) = flatten X α β A * flatten X α β B :=
  (Matrix.submatrix_mul_equiv A B _ (Equiv.curry β α X.D) _).symm

theorem flat_trace (X : Packet L) (A : Sq (words (words X α) β).D) :
    (flatten X α β A).trace = A.trace :=
  (Equiv.curry β α X.D).sum_comp (fun x => A x x)

theorem flat_link (X : Packet L) (α β : Type) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    Links (words X (β × α)) (words (words X α) β) (permute (Equiv.curry β α X.D)) := by
  intro i
  let e := Equiv.curry β α X.D
  let M : Sq (β → α → X.D) := (words (words X α) β).val i
  let N : Sq (β × α → X.D) := (words X (β × α)).val i
  have a : M.submatrix e e = N := by
    ext x y : 1
    exact (Fintype.prod_prod_type (fun j => X.val i (x j) (y j))).symm
  change permute e * M = N * permute e
  rw [← a,← permute_sandwich,Matrix.mul_assoc _ (permute e)ᴴ,permute_iso,Matrix.mul_one]

theorem flat_evaluate [Fintype L] (r : Ordinary v g) (X : Packet L)
    (A : Sq (words (words X α) β).D) :
    evaluate r (words X (β × α)) (flatten X α β A) =
      evaluate r (words (words X α) β) A := by
  let e := Equiv.curry β α X.D
  apply evaluate_move r (permute_iso e) (permute_coiso e) (flat_link X α β)
  let M : Sq (β → α → X.D) := A
  change permute e * M = M.submatrix e e * permute e
  rw [← permute_sandwich,Matrix.mul_assoc _ (permute e)ᴴ,permute_iso,Matrix.mul_one]

theorem outer_slot (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] (σ : Perm β) :
    flatten X α β (slotRep (words X α) β σ) =
      slotRep X (β × α) (Equiv.prodCongr σ (Equiv.refl α)) := by
  ext x y : 1
  let e := Equiv.curry β α X.D
  let f := Equiv.prodCongr σ (Equiv.refl α)
  change (1 : Sq (β → α → X.D)) (e (x ∘ f)) (e y) =
    (1 : Sq (β × α → X.D)) (x ∘ f) y
  exact congrArg (fun M : Sq (β × α → X.D) => M (x ∘ f) y) (submatrix_one_equiv e)

end ExteriorPowers
#print axioms ExteriorPowers.flatten
#print axioms ExteriorPowers.flat_mul
#print axioms ExteriorPowers.flat_trace
#print axioms ExteriorPowers.flat_link
#print axioms ExteriorPowers.flat_evaluate
#print axioms ExteriorPowers.outer_slot
