import AnchorState

noncomputable section
namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def twin (p q : A →ₐ[ℝ] ℝ) : Submodule ℝ A := p.toLinearMap.ker ⊓ q.toLinearMap.ker

def twinAct (p q : A →ₐ[ℝ] ℝ) (a : A) (v : twin p q) : twin p q :=
  ⟨a * v.val, by
    have hp : p v.val = 0 := v.property.1
    have hq : q v.val = 0 := v.property.2
    change p (a * v.val) = 0 ∧ q (a * v.val) = 0
    rw [map_mul, map_mul, hp, hq, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩⟩

theorem twinAct_val (p q : A →ₐ[ℝ] ℝ) (a : A) (v : twin p q) :
    (twinAct p q a v).val = a * v.val := rfl

theorem twinAct_mul (p q : A →ₐ[ℝ] ℝ) (a b : A) (v : twin p q) :
    twinAct p q (a * b) v = twinAct p q a (twinAct p q b v) :=
  Subtype.ext (mul_assoc a b v.val)

def twinActionMap (p q : A →ₐ[ℝ] ℝ) (v : twin p q) : A →ₗ[ℝ] twin p q where
  toFun a := twinAct p q a v
  map_add' a b := Subtype.ext (add_mul a b v.val)
  map_smul' r a := Subtype.ext (smul_mul_assoc r a v.val)

structure TwinCone (p q : A →ₐ[ℝ] ℝ) (S : Set A) (K : Set (twin p q)) : Prop where
  zero : (0 : A) ∈ S
  one : (1 : A) ∈ S
  add : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S
  smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ S → a • x ∈ S
  mul : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S
  stable : ∀ a ∈ S, ∀ v ∈ K, twinAct p q a v ∈ K

def twinExcess (p q : A →ₐ[ℝ] ℝ) (K : Set (twin p q)) (S : Set A)
    (w : twin p q) : Set (twin p q) :=
  {v | ∃ z ∈ S, v + twinAct p q z w ∈ K}

variable {p q : A →ₐ[ℝ] ℝ} {e : twin p q} {K : Set (twin p q)} {S : Set A}

theorem twin_subset (m : TwinCone p q S K) (w : twin p q) : K ⊆ twinExcess p q K S w := by
  intro v hv
  refine ⟨0, m.zero, ?_⟩
  rw [show twinAct p q 0 w = 0 from map_zero (twinActionMap p q w), add_zero]
  exact hv

theorem twin_neg (b : OrderBase K e) (m : TwinCone p q S K) (w : twin p q) :
    -w ∈ twinExcess p q K S w := by
  refine ⟨1, m.one, ?_⟩
  rw [show twinAct p q 1 w = w from Subtype.ext (one_mul w.val), neg_add_cancel]
  exact b.zero

theorem twin_base (b : OrderBase K e) (m : TwinCone p q S K) {w : twin p q}
    (bad : ∀ z ∈ S, z ≠ 0 → twinAct p q z w ∉ K) : OrderBase (twinExcess p q K S w) e := by
  refine ⟨twin_subset m w b.zero, ?_, ?_, twin_subset m w b.unit, ?_, ?_⟩
  · rintro x y ⟨z, hz, hx⟩ ⟨t, ht, hy⟩
    refine ⟨z + t, m.add hz ht, ?_⟩
    rw [show twinAct p q (z + t) w = twinAct p q z w + twinAct p q t w from map_add (twinActionMap p q w) z t,
      add_add_add_comm]
    exact b.add hx hy
  · rintro a x ha ⟨z, hz, hx⟩
    refine ⟨a • z, m.smul ha hz, ?_⟩
    rw [show twinAct p q (a • z) w = a • twinAct p q z w from map_smul (twinActionMap p q w) a z, ← smul_add]
    exact b.smul ha hx
  · rintro ⟨z, hz, ht⟩
    by_cases h : z = 0
    · rw [h, show twinAct p q 0 w = 0 from map_zero (twinActionMap p q w), add_zero] at ht
      exact b.proper ht
    · have hp := b.add b.unit ht
      rw [← add_assoc, add_neg_cancel, zero_add] at hp
      exact bad z hz h hp
  · intro v
    obtain ⟨a, ha⟩ := b.bound v
    exact ⟨a, twin_subset m w ha⟩

theorem twin_cone (m : TwinCone p q S K) (w : twin p q) :
    TwinCone p q S (twinExcess p q K S w) := by
  refine ⟨m.zero, m.one, m.add, m.smul, m.mul, ?_⟩
  rintro a ha v ⟨z, hz, hv⟩
  refine ⟨a * z, m.mul ha hz, ?_⟩
  rw [twinAct_mul, show twinAct p q a v + twinAct p q a (twinAct p q z w) = twinAct p q a (v + twinAct p q z w) from
    Subtype.ext (mul_add a v.val (twinAct p q z w).val).symm]
  exact m.stable a ha _ hv

end AnchorRates

#print axioms AnchorRates.twin
#print axioms AnchorRates.twinAct
#print axioms AnchorRates.twinAct_val
#print axioms AnchorRates.twinAct_mul
#print axioms AnchorRates.twinActionMap
#print axioms AnchorRates.TwinCone
#print axioms AnchorRates.twinExcess
#print axioms AnchorRates.twin_subset
#print axioms AnchorRates.twin_neg
#print axioms AnchorRates.twin_base
#print axioms AnchorRates.twin_cone
