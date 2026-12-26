import BlockSupply
noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 2500000
variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R}

structure UnitCone (q : Set R) : Prop where
  one : (1:R) ∈ q
  add : ∀ {x y : R}, x ∈ q → y ∈ q → x+y ∈ q
  scale : ∀ {r : ℝ} {x : R}, 0 ≤ r → x ∈ q → r • x ∈ q
  proper : (-1:R) ∉ q
  bound : ∀ x : R, ∃ c : ℝ, 0 < c ∧ c • (1:R) - x ∈ q

structure Products (S : Set R) : Prop where
  one : (1:R) ∈ S
  add : ∀ {x y : R}, x ∈ S → y ∈ S → x+y ∈ S
  scale : ∀ {r : ℝ} {x : R}, 0 ≤ r → x ∈ S → r • x ∈ S
  mul : ∀ {x y : R}, x ∈ S → y ∈ S → x*y ∈ S
  span : ∀ x : R, ∃ a ∈ S, ∃ b ∈ S, x = a-b

def Stable (S q : Set R) : Prop := ∀ {x y}, x ∈ S → y ∈ q → x*y ∈ q

def Extreme (S q : Set R) : Prop :=
  ∀ {p : Set R}, UnitCone p → Stable S p → q ⊆ p → p ⊆ q

def Line (q : Set R) (x : R) : Prop := x ∈ q ∧ -x ∈ q

def LimitSet (q : Set R) (z : R) : Set ℝ :=
  {r | ∃ x ∈ q, r • x - z*x - 1 ∈ q}

theorem UnitCone.zero (h : UnitCone q) : (0:R) ∈ q := by
  simpa using h.scale (show (0:ℝ) ≤ 0 from le_rfl) h.one

theorem UnitCone.real (h : UnitCone q) {r : ℝ} (a : r • (1:R) ∈ q) : 0 ≤ r := by
  by_contra! neg
  have b := h.scale (show 0 ≤ -r⁻¹ by simp [neg.le]) a
  rw [smul_smul,neg_mul,inv_mul_cancel₀ neg.ne,neg_smul,one_smul] at b
  exact h.proper b

end JointGrid
#print axioms JointGrid.UnitCone
#print axioms JointGrid.Products
#print axioms JointGrid.Stable
#print axioms JointGrid.Extreme
#print axioms JointGrid.Line
#print axioms JointGrid.LimitSet
#print axioms JointGrid.UnitCone.zero
#print axioms JointGrid.UnitCone.real
