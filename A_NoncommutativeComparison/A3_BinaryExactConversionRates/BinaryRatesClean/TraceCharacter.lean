import SlotCharacter
import TraceProduct
import WordRename
import WordProduct

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv
variable [Fintype L] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem evaluate_move (r : Ordinary v g) {U : Matrix X.D Y.D ℂ}
    {A : Sq X.D} {B : Sq Y.D} (i : Uᴴ * U = 1) (j : U * Uᴴ = 1)
    (t : Links X Y U) (h : U * B = A * U) :
    evaluate r X A = evaluate r Y B := by
  unfold evaluate
  calc
    _ = (matrixOf r X * A * U * Uᴴ).trace := by
      rw [Matrix.mul_assoc _ U, j,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_assoc _ A,← h,← Matrix.mul_assoc,
        (represents r X).natural (represents r Y) t,
        Matrix.mul_assoc U,Matrix.trace_mul_cycle U,i,Matrix.one_mul]

theorem words_value (r : Ordinary v g) (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] :
    g (words X α) = (g X)^(Fintype.card α) := by
  rw [← ordinary_power r]
  let e := Fintype.equivFin α
  apply ordinary_move r (Equiv.arrowCongr e (Equiv.refl X.D))
  intro i
  ext x y : 1
  exact e.symm.prod_comp (fun k => X.val i (x k) (y k))

def readPerm (r : Ordinary v g) (X : Packet L) (π : Perm α) : ℂ :=
  evaluate r (words X α) (slotRep X α π) / (g (words X α) : ℂ)

theorem read_move (r : Ordinary v g) (X : Packet L) (e : α ≃ β) {π : Perm α} {σ : Perm β}
    (h : ∀ i, e (π i) = σ (e i)) : readPerm r X π = readPerm r X σ := by
  obtain ⟨U,i,j,t,b⟩ := word_move X e h
  rw [readPerm,readPerm,evaluate_move r i j t b,← r.unitary _ _ U i j t]

theorem read_product (r : Ordinary v g) (X : Packet L) (π : Perm α) (σ : Perm β) :
    readPerm r X (Perm.sumCongr π σ) = readPerm r X π * readPerm r X σ := by
  obtain ⟨U,i,j,t,b⟩ := word_product X π σ
  rw [readPerm,readPerm,readPerm,evaluate_move r i j t b,← r.unitary _ _ U i j t,r.mul,
    Complex.ofReal_mul, evaluate_product r (slot_links X π) (slot_links X σ),div_mul_div_comm]

theorem read_one (r : Ordinary v g) (X : Packet L) [Nonempty X.D] (α : Type)
    [Fintype α] [DecidableEq α] : readPerm r X (1 : Perm α) = 1 := by
  have ne := pow_ne_zero (Fintype.card α) (Complex.ofReal_ne_zero.mpr (r.pos X ‹_›).ne')
  rw [readPerm,map_one,evaluate,Matrix.mul_one,(represents r _).tr,words_value r,
    Complex.ofReal_pow,div_self ne]

def characterOf (r : Ordinary v g) (X : Packet L) [Nonempty X.D] : Character where
  val := readPerm r X
  move := fun e => read_move r X e
  split := read_product r X
  unit := read_one r X

end TraceStates
#print axioms TraceStates.evaluate_move
#print axioms TraceStates.words_value
#print axioms TraceStates.readPerm
#print axioms TraceStates.read_move
#print axioms TraceStates.read_product
#print axioms TraceStates.read_one
#print axioms TraceStates.characterOf
