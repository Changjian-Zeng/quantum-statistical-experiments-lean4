import Mathlib

namespace PositiveCharacters

variable {T : Type*}

def Strict (x : T → ℝ) : Prop := ∀ i, 0 < x i

structure Character (F : (T → ℝ) → ℝ) : Prop where
  pos : ∀ x, Strict x → 0 < F x
  one : F 1 = 1
  mul : ∀ x, Strict x → ∀ y, Strict y → F (x*y) = F x * F y

def DegreeOne (F : (T → ℝ) → ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ x, Strict x → F (a • x) = a * F x

def DegreeZero (F : (T → ℝ) → ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ x, Strict x → F (a • x) = F x

def Super (F : (T → ℝ) → ℝ) :=
  ∀ x, Strict x → ∀ y, Strict y → F x + F y ≤ F (x+y)

def Sub (F : (T → ℝ) → ℝ) :=
  ∀ x, Strict x → ∀ y, Strict y → F (x+y) ≤ F x + F y

def Tropical (F : (T → ℝ) → ℝ) :=
  ∀ x, Strict x → ∀ y, Strict y → F (x+y) ≤ max (F x) (F y)

noncomputable def axis (i : T) (a : ℝ) : T → ℝ := by
  classical
  exact fun j => if j = i then a else 1

@[simp] theorem axis_same (i : T) (a : ℝ) : axis i a i = a := by simp [axis]
theorem axis_ne {i j : T} (h : j ≠ i) (a : ℝ) : axis i a j = 1 := by simp [axis,h]
theorem axis_pos (i : T) {a : ℝ} (ha : 0 < a) : Strict (axis i a) := by
  intro j
  by_cases e : j = i
  · rwa [e,axis_same]
  rw [axis_ne e]
  exact zero_lt_one

theorem strict_one : Strict (1 : T → ℝ) := fun _ => zero_lt_one
theorem axis_one (i : T) : axis i 1 = 1 := by ext j; simp [axis]

end PositiveCharacters
