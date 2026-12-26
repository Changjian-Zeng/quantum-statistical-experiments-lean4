import ScalarCone
noncomputable section
namespace JointGrid
universe u
open Set
set_option maxHeartbeats 2500000
variable {R : Type u} [CommRing R] [Algebra ℝ R] {q S : Set R}

open scoped NNReal
variable {A : Type u} [CommSemiring A] [Algebra ℝ≥0 A] {P : A → A → Prop}

structure Compatible (P : A → A → Prop) : Prop where
  refl : ∀ x, P x x
  trans : ∀ {x y z}, P x y → P y z → P x z
  add : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v)
  mul : ∀ {x y}, P x y → ∀ z, P (x*z) (y*z)
  zero : ∀ x, P 0 x
  finite : ∀ x, ¬ P (1+x) x
  upper : ∀ x, ∃ t : ℝ≥0, P x (t • (1:A))
  lower : ∀ x, x ≠ 0 → ∃ t : ℝ≥0, P (1:A) (t • x)

def Comparable (P : A → A → Prop) (x y : A) : Prop :=
  ∀ f : A →+* ℝ, (∀ a b, P a b → f a ≤ f b) → f x ≤ f y

structure Realization (f : A →+* R) : Prop where
  span : ∀ x : R, ∃ a b : A, x = f a - f b
  diff : ∀ a b, f a = f b → ∃ z, a+z=b+z
  scale : ∀ (r : ℝ≥0) (x : A), f (r • x) = (r:ℝ) • f x

def positiveSet (f : A →+* R) : Set R := Set.range f

def orderSet (P : A → A → Prop) (f : A →+* R) : Set R :=
  {r | ∃ a b : A, P a b ∧ r = f b - f a}

variable {f : A →+* R}

theorem Compatible.scale (h : Compatible P) {a b : A} (p : P a b) (r : ℝ≥0) :
    P (r • a) (r • b) := by
  simpa only [mul_smul_comm,mul_one] using h.mul p (r • (1:A))

theorem positive_mul (hf : Realization f) : Products (positiveSet f) := by
  refine ⟨⟨1,map_one f⟩,?_,?_,?_,?_⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add f _ _⟩
  · rintro r _ hr ⟨a,rfl⟩
    exact ⟨r.toNNReal • a,by rw [hf.scale,Real.coe_toNNReal _ hr]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul f _ _⟩
  · intro x
    obtain ⟨a,b,e⟩ := hf.span x
    exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩

omit [Algebra ℝ R] in
theorem positive_stable (h : Compatible P) (f : A →+* R) :
    Stable (positiveSet f) (orderSet P f) := by
  rintro _ _ ⟨c,rfl⟩ ⟨a,b,ab,rfl⟩
  exact ⟨_,_,h.mul ab c,by rw [mul_comm,sub_mul,map_mul,map_mul]⟩

theorem unit_order (h : Compatible P) (hf : Realization f) : UnitCone (orderSet P f) := by
  refine ⟨⟨0,1,h.zero 1,by simp⟩,?_,?_,?_,?_⟩
  · rintro _ _ ⟨a,b,ab,rfl⟩ ⟨c,d,cd,rfl⟩
    exact ⟨_,_,h.add ab cd,by rw [map_add,map_add]; abel⟩
  · rintro r _ hr ⟨a,b,ab,rfl⟩
    exact ⟨_,_,h.scale ab r.toNNReal,by rw [hf.scale,hf.scale,Real.coe_toNNReal _ hr,smul_sub]⟩
  · rintro ⟨a,b,ab,e⟩
    obtain ⟨z,eq⟩ := hf.diff (1+b) a (by rw [map_add,map_one]; linear_combination -e)
    apply h.finite (b+z)
    rw [← add_assoc,eq]
    exact h.add ab (h.refl z)
  · intro x
    obtain ⟨a,b,rfl⟩ := hf.span x
    obtain ⟨t,at'⟩ := h.upper a
    refine ⟨(t:ℝ)+1,by positivity,a, t • (1:A)+(1+b),?_,?_⟩
    · simpa using h.add at' (h.zero (1+b))
    · rw [map_add,hf.scale,map_one,map_add,map_one,add_smul,one_smul]
      abel

end JointGrid
#print axioms JointGrid.Compatible
#print axioms JointGrid.Comparable
#print axioms JointGrid.Realization
#print axioms JointGrid.positiveSet
#print axioms JointGrid.orderSet
#print axioms JointGrid.Compatible.scale
#print axioms JointGrid.positive_mul
#print axioms JointGrid.positive_stable
#print axioms JointGrid.unit_order
