import AnchorFixedCancelSource
import AnchorBoundBase
import AnchorMaximum

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open scoped NNReal
open Filter Topology

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]
    {ν : A →ₐ[ℝ] ℝ} {f : B →+* A} {R : B → B → Prop} {u : ℝ → B} {x y : B}

structure SourceFrame (ν : A →ₐ[ℝ] ℝ) (f : B →+* A) (R : B → B → Prop) (u : ℝ → B) : Prop where
  ord : SourceOrder R u
  kernel : ∀ x y : B, f x = f y → ∃ z, x + z = y + z
  span : ∀ a : A, ∃ x y : B, a = f x - f y
  scale : ∀ (c : ℝ≥0) (x : B), f (c • x) = (c:ℝ) • f x
  anchor : ∀ t, ν (f (u t)) = 1
  preserve : ∀ {x y}, R x y → ν (f x) = ν (f y)
  norm : ∀ z : B, z ≠ 0 → ∃ c : ℝ≥0, 0 < c ∧ SourceBox R u (c • z)
  trace : ∃ g : B →+ ℝ, (∀ x y, R x y → g x ≤ g y) ∧ g 1 < g (u 1)

def sourceUnit (d : SourceFrame ν f R u) : ν.toLinearMap.ker :=
  ⟨f (u 1) - 1, by
    change ν (f (u 1) - 1) = 0
    rw [map_sub,d.anchor,map_one,sub_self]⟩

theorem source_valid (d : SourceFrame ν f R u) (p : R x y) :
    ∃ v ∈ sourceCone ν f R, v.val = f y - f x := by
  have h : f y - f x ∈ ν.toLinearMap.ker := by
    change ν (f y - f x) = 0
    rw [map_sub,d.preserve p,sub_self]
  exact ⟨⟨_,h⟩,⟨x,y,p,rfl⟩,rfl⟩

theorem source_boxes (d : SourceFrame ν f R u) (h : SourceBox R u x) :
    Brackets ν (sourceCone ν f R) (fun t => f (u t)) (f x) := by
  obtain ⟨a,b,p,q⟩ := h
  exact ⟨a,b,source_valid d p,source_valid d q⟩

theorem source_mult (d : SourceFrame ν f R u) :
    MultCone ν (Set.range f) (sourceCone ν f R) := by
  refine ⟨⟨0,map_zero f⟩,⟨1,map_one f⟩,?_,?_,?_,?_⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add f a b⟩
  · rintro c _ hc ⟨a,rfl⟩
    exact ⟨c.toNNReal • a,by rw [d.scale,Real.coe_toNNReal _ hc]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul f a b⟩
  · rintro _ ⟨a,rfl⟩ v ⟨b,c,p,h⟩
    refine ⟨_,_,d.ord.mul p a,?_⟩
    rw [act_val,h,map_mul,map_mul,mul_sub,mul_comm _ (f a),mul_comm (f b) (f a)]

theorem source_proper (d : SourceFrame ν f R u) :
    -sourceUnit d ∉ sourceCone ν f R := by
  rintro ⟨a,b,p,h⟩
  change -(f (u 1) - 1) = f b - f a at h
  rw [neg_sub] at h
  have eq : f (1 + a) = f (b + u 1) := by
    rw [map_add,map_add,map_one]
    exact sub_eq_sub_iff_add_eq_add.mp h
  obtain ⟨z,hz⟩ := d.kernel _ _ eq
  obtain ⟨g,mono,l⟩ := d.trace
  have v := congrArg g hz
  simp only [map_add] at v
  linarith [mono _ _ p]

theorem source_shift (d : SourceFrame ν f R u) :
    ScalarShift ν (sourceCone ν f R) (sourceUnit d) (fun t => f (u t)) := by
  refine ⟨by rw [d.ord.zero,map_one],fun a b => ?_,d.anchor,rfl,fun t ht => ?_⟩
  · rw [d.ord.shift,map_mul]
  · simpa only [d.ord.zero,map_one] using source_valid d (d.ord.mono ht)

end AnchorRates
#print axioms AnchorRates.SourceFrame
#print axioms AnchorRates.sourceUnit
#print axioms AnchorRates.source_valid
#print axioms AnchorRates.source_boxes
#print axioms AnchorRates.source_mult
#print axioms AnchorRates.source_proper
#print axioms AnchorRates.source_shift

