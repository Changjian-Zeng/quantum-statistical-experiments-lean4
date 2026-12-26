import RowChoice
import RowSpectrum

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}


structure Letter (X : Table T) where
  x : T → ℝ
  nn : ∀ i, 0 ≤ x i
  equal : ∀ i j, X.row i = X.row j → x i = x j
  inc : ∀ i j, contains (X.row i) (X.row j) → x i ≠ 0 → x j ≠ 0

@[ext] theorem Letter.ext {v w : Letter X} (h : ∀ i, v.x i = w.x i) : v = w := by
  cases v
  cases w
  congr 1
  exact funext h

instance : One (Letter X) :=
  ⟨⟨1,fun _ => zero_le_one,fun _ _ _ => rfl,fun _ _ _ _ => one_ne_zero⟩⟩

instance : Zero (Letter X) :=
  ⟨⟨0,fun _ => le_rfl,fun _ _ _ => rfl,fun _ _ _ k => k⟩⟩

instance : Mul (Letter X) :=
  ⟨fun v w => ⟨v.x*w.x,fun i => mul_nonneg (v.nn i) (w.nn i),
    fun i j e => by simp [v.equal i j e,w.equal i j e],
    fun i j h k => mul_ne_zero (v.inc i j h (left_ne_zero_of_mul k))
      (w.inc i j h (right_ne_zero_of_mul k))⟩⟩

instance : Add (Letter X) :=
  ⟨fun v w => ⟨v.x+w.x,fun i => add_nonneg (v.nn i) (w.nn i),
    fun i j e => by simp [v.equal i j e,w.equal i j e],by
      intro i j h k
      change v.x i + w.x i ≠ 0 at k
      change v.x j + w.x j ≠ 0
      by_cases e : v.x i = 0
      · rw [e,zero_add] at k
        exact (add_pos_of_nonneg_of_pos (v.nn j) (lt_of_le_of_ne
          (w.nn j) (w.inc i j h k).symm)).ne'
      exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (v.nn j)
        (v.inc i j h e).symm) (w.nn j)).ne'⟩⟩

@[simp] theorem Letter.one (i : T) : (1 : Letter X).x i = 1 := rfl
@[simp] theorem Letter.zero (i : T) : (0 : Letter X).x i = 0 := rfl
@[simp] theorem Letter.mul (v w : Letter X) (i : T) : (v*w).x i = v.x i*w.x i := rfl
@[simp] theorem Letter.add (v w : Letter X) (i : T) : (v+w).x i = v.x i+w.x i := rfl

def atIndex (A : ArrayTable X) (a : A.I) : Letter X :=
  ⟨fun i => A.row i a,fun i => A.nn i a,fun i j e => congrFun (A.equal i j e) a,
    fun i j h => A.inc i j h a⟩

def padded (v : J → Letter X) : ArrayTable X where
  I := Option J
  row i j := j.elim 1 (fun a => (v a).x i)
  nn i j := by cases j with
    | none => exact zero_le_one
    | some a => exact (v a).nn i
  equal i k h := by
    ext j
    cases j with
    | none => rfl
    | some a => exact (v a).equal i k h
  inc i k h j := by cases j with
    | none => exact fun _ => one_ne_zero
    | some a => exact (v a).inc i k h
  common := ⟨none,fun _ => one_ne_zero⟩

def single (v : Letter X) := padded (fun _ : Unit => v)

def value (F : RowCompare.System X → ℝ) (v : Letter X) :=
  F (state (single v)) - F 1

structure Additive (F : RowCompare.System X → ℝ) : Prop where
  one : F 1 = 1
  sum : ∀ A B, F (A+B) = F A + F B

structure Character (F : RowCompare.System X → ℝ) : Prop extends Additive F where
  pos : ∀ A, 0 < F A
  mul : ∀ A B, F (A*B) = F A * F B

end RowMask
