import RowSystems
import Mathlib.Algebra.Ring.Basic

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

inductive Layer (M : Type*) where
  | nil
  | block (a : M)

open Layer

def plus : Layer M → Layer M → Layer M
  | nil, b => b
  | a, nil => a
  | block a, block b => block (a+b)

def times : Layer M → Layer M → Layer M
  | block a, block b => block (a*b)
  | _, _ => nil

instance layerBase : Zero (Layer M) := ⟨nil⟩
instance layerId : One (Layer M) := ⟨block 1⟩
instance layerAdd : Add (Layer M) := ⟨plus⟩
instance layerMul : Mul (Layer M) := ⟨times⟩

theorem layer_left (a b c : Layer M) : a*(b+c) = a*b + a*c := by
  change times a (plus b c) = plus (times a b) (times a c)
  cases a <;> cases b <;> cases c <;> simp [times,plus,mul_add]

theorem layer_comm (a b : Layer M) : a*b = b*a := by
  change times a b = times b a
  cases a <;> cases b <;> simp [times,mul_comm]

instance layerRing : CommSemiring (Layer M) where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc a b c := by
    change plus (plus a b) c = plus a (plus b c)
    cases a <;> cases b <;> cases c <;> simp [plus,add_assoc]
  add_zero a := by cases a <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by
    change plus a b = plus b a
    cases a <;> cases b <;> simp [plus,add_comm]
  mul_assoc a b c := by
    change times (times a b) c = times a (times b c)
    cases a <;> cases b <;> cases c <;> simp [times,mul_assoc]
  one_mul a := by
    change times (block 1) a = a
    cases a <;> simp [times]
  mul_one a := by
    change times a (block 1) = a
    cases a <;> simp [times]
  mul_comm := layer_comm
  left_distrib := layer_left
  right_distrib a b c := by rw [layer_comm,layer_left,layer_comm c,layer_comm c]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

theorem layer_times (x y : M) : Layer.block (x*y) = Layer.block x * Layer.block y := rfl

theorem layer_plus (x y : M) : Layer.block (x+y) = Layer.block x + Layer.block y := rfl

end RowCompare

#print axioms RowCompare.Layer
#print axioms RowCompare.plus
#print axioms RowCompare.times
#print axioms RowCompare.layerBase
#print axioms RowCompare.layerId
#print axioms RowCompare.layerAdd
#print axioms RowCompare.layerMul
#print axioms RowCompare.layer_left
#print axioms RowCompare.layer_comm
#print axioms RowCompare.layerRing
#print axioms RowCompare.layer_times
#print axioms RowCompare.layer_plus
