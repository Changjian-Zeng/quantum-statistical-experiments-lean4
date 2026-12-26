import PairPinAlgebra
import AnchorResult
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
variable {U x y : Space} {k j : ℕ}

def Covers (U : Space) (k : ℕ) (x : Space) : Prop :=
  ∃ (r : ℝ≥0) (z : Space), Rel (r • U^k) (x + z)

theorem covered (h : Rel (U ^ k) x) : Covers U k x :=
  ⟨1,0,by simpa using h⟩

theorem covers_base (U : Space) (k : ℕ) : Covers U k (U^k) := covered (rel_refl _)

theorem covers_mul (h : Covers U k x) (g : Covers U j y) : Covers U (k+j) (x*y) := by
  obtain ⟨a,z,h⟩ := h
  obtain ⟨b,w,g⟩ := g
  refine ⟨a*b, x*w + z*(y+w), ?_⟩
  have t := rel_trans (rel_mul h (b • U^j)) (by
    rw [mul_comm]
    exact rel_mul g (x+z))
  rw [pow_add, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  rw [mul_comm (y+w), add_mul, mul_add x, add_assoc] at t
  exact t

theorem covers_add (h : Covers U k x) (g : Covers U k y) : Covers U k (x+y) := by
  obtain ⟨a,z,h⟩ := h
  obtain ⟨b,w,g⟩ := g
  exact ⟨a+b,z+w,by rw [add_smul, add_add_add_comm]; exact rel_add h g⟩

theorem covers_scale (h : Covers U k x) (r : ℝ≥0) : Covers U k (r • x) := by
  obtain ⟨a,z,h⟩ := h
  exact ⟨r*a,r • z,by rw [mul_smul,← smul_add]; exact rel_smul h r⟩

theorem covers_lower (h : Covers U k x) (g : Rel x y) : Covers U k y := by
  obtain ⟨a,z,h⟩ := h
  exact ⟨a,z,rel_trans h (rel_add g (rel_refl _))⟩

abbrev RingAt (U : Space) := Localization.Away U

def node (U : Space) (k : ℕ) (x : Space) : RingAt U :=
  algebraMap Space (RingAt U) x * (IsLocalization.Away.invSelf U : RingAt U) ^ k

theorem node_mul (U : Space) (k j : ℕ) (x y : Space) :
    node U (k+j) (x*y) = node U k x * node U j y := by
  simp only [node,map_mul,pow_add]
  ac_rfl

theorem node_add (U : Space) (k : ℕ) (x y : Space) :
    node U k (x+y) = node U k x + node U k y := by
  simp only [node,map_add,add_mul]

theorem node_base (U : Space) (k : ℕ) : node U k (U^k) = 1 := by
  rw [node,map_pow,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow]

theorem node_scale (U : Space) (k : ℕ) (r : ℝ≥0) (x : Space) :
    node U k (r • x) = r • node U k x := by
  simp only [node,Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply ℝ≥0 Space (RingAt U),
    mul_assoc]

theorem node_shift (U : Space) (k j : ℕ) (x : Space) :
    node U (k+j) (x * U^j) = node U k x := by
  rw [node_mul,node_base,mul_one]

theorem node_cancel {U : Space} {k : ℕ} (h : node U k x = node U k y) :
    ∃ j : ℕ, x * U^j = y * U^j := by
  have eq : algebraMap Space (RingAt U) x = algebraMap Space (RingAt U) y := by
    have e := congrArg (fun a => a * (algebraMap Space (RingAt U) U)^k) h
    simp only [node,mul_assoc,← mul_pow,mul_comm (IsLocalization.Away.invSelf U),
      IsLocalization.Away.mul_invSelf,one_pow,mul_one] at e
    exact e
  obtain ⟨⟨w,j,rfl⟩,p⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers U) _).mp eq
  exact ⟨j,by rw [mul_comm x,mul_comm y]; exact p⟩

def layers (U : Space) : Subalgebra ℝ≥0 (RingAt U) where
  carrier := {v | ∃ k x, Covers U k x ∧ node U k x = v}
  add_mem' := by
    rintro _ _ ⟨k,a,p,rfl⟩ ⟨j,b,q,rfl⟩
    refine ⟨k+j,a*U^j + b*U^k,covers_add (covers_mul p (covers_base U j))
      (by rw [add_comm]; exact covers_mul q (covers_base U k)),?_⟩
    rw [node_add,node_shift,add_comm k j,node_shift]
  mul_mem' := by
    rintro _ _ ⟨k,a,p,rfl⟩ ⟨j,b,q,rfl⟩
    exact ⟨k+j,a*b,covers_mul p q,node_mul U k j a b⟩
  algebraMap_mem' := by
    intro r
    refine ⟨0,r • U^0,covers_scale (covers_base U 0) r,?_⟩
    rw [node_scale,node_base,Algebra.smul_def,mul_one]
  zero_mem' := by
    exact ⟨0,(0:ℝ≥0) • U^0,covers_scale (covers_base U 0) 0,by rw [node_scale,zero_smul]⟩
  one_mem' := ⟨0,U^0,covers_base U 0,node_base U 0⟩

def layer (h : Covers U k x) : layers U := ⟨node U k x,k,x,h,rfl⟩

theorem layer_surj (v : layers U) : ∃ k x, ∃ h : Covers U k x, layer h = v := by
  obtain ⟨k,x,h,e⟩ := v.property
  exact ⟨k,x,h,Subtype.ext e⟩

theorem layer_mass (nu : N U) (i : Fin 2) :
    ∃ ν : layers U →+* ℝ, (∀ (c : ℝ≥0) x, ν (c • x) = (c:ℝ)*ν x) ∧
      ∀ {k x} (h : Covers U k x), ν (layer h) = mass i x := by
  have unit : IsUnit (mass i U) := by rw [nu i]; exact isUnit_one
  let t : RingAt U →+* ℝ := IsLocalization.Away.lift U unit
  have h (x : Space) : t (algebraMap _ _ x) = mass i x := IsLocalization.Away.lift_eq U unit x
  have inv : t (IsLocalization.Away.invSelf U) = 1 := by
    have e := congrArg t (IsLocalization.Away.mul_invSelf U (S := RingAt U))
    rwa [map_mul,map_one,h,nu i,one_mul] at e
  have ev {k : ℕ} {x : Space} (p : Covers U k x) : t (layer p).val = mass i x := by
    change t (node U k x) = _
    rw [node,map_mul,h,map_pow,inv,one_pow,mul_one]
  refine ⟨t.comp (layers U).val.toRingHom, ?_, fun p => ev p⟩
  intro c y
  obtain ⟨k,x,p,rfl⟩ := layer_surj y
  change t (c • node U k x) = (c:ℝ) * t (layer p).val
  rw [← node_scale, ev p, ← mass_scale]
  exact ev (covers_scale p c)

end TwinPin
#print axioms TwinPin.Covers
#print axioms TwinPin.covered
#print axioms TwinPin.covers_base
#print axioms TwinPin.covers_mul
#print axioms TwinPin.covers_add
#print axioms TwinPin.covers_scale
#print axioms TwinPin.covers_lower
#print axioms TwinPin.RingAt
#print axioms TwinPin.node
#print axioms TwinPin.node_mul
#print axioms TwinPin.node_add
#print axioms TwinPin.node_base
#print axioms TwinPin.node_scale
#print axioms TwinPin.node_shift
#print axioms TwinPin.node_cancel
#print axioms TwinPin.layers
#print axioms TwinPin.layer
#print axioms TwinPin.layer_surj
#print axioms TwinPin.layer_mass