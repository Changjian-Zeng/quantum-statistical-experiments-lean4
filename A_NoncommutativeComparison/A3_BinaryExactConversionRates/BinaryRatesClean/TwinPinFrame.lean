import TwinPinLayer
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
structure Frame (U : Space) (A : Type 1) [CommRing A] [Algebra ℝ A] where
  f : layers U →+* A
  cancel : ∀ x y, f x = f y → ∃ z, x + z = y + z
  span : ∀ a, ∃ x y, a = f x - f y
  scale : ∀ (c : ℝ≥0) x, f (c • x) = (c:ℝ) • f x
  ν : Fin 2 → A →ₐ[ℝ] ℝ
  eval : ∀ i {k x} (h : Covers U k x), ν i (f (layer h)) = mass i x

theorem make_frame (nu : N U) :
    ∃ (A : Type 1) (_ : CommRing A) (_ : Algebra ℝ A), Nonempty (Frame U A) := by
  obtain ⟨A,r,t,f,c,s,m⟩ := completion_ring (layers U)
  have h (i : Fin 2) : ∃ p : A →ₐ[ℝ] ℝ, ∀ {k x} (h : Covers U k x),
      p (f (layer h)) = mass i x := by
    obtain ⟨v,sc,e⟩ := layer_mass nu i
    obtain ⟨p,eq⟩ := completion_lift f c s m v sc
    exact ⟨p, fun a => (eq _).trans (e a)⟩
  choose ν eq using h
  exact ⟨A,r,t,⟨f,c,s,m,ν,eq⟩⟩

variable (d : Frame U A)

def atLayer (h : Covers U k x) := d.f (layer h)

theorem at_add (a : Covers U k x) (b : Covers U k y) :
    atLayer d (covers_add a b) = atLayer d a + atLayer d b := by
  unfold atLayer
  rw [← map_add]
  exact congrArg d.f (Subtype.ext (node_add U k x y))

theorem at_mul (a : Covers U k x) (b : Covers U j y) :
    atLayer d (covers_mul a b) = atLayer d a * atLayer d b := by
  unfold atLayer
  rw [← map_mul]
  exact congrArg d.f (Subtype.ext (node_mul U k j x y))

theorem at_base (k : ℕ) : atLayer d (covers_base U k) = 1 := by
  unfold atLayer
  rw [← map_one d.f]
  exact congrArg d.f (Subtype.ext (node_base U k))

theorem at_scale (a : Covers U k x) (c : ℝ≥0) :
    atLayer d (covers_scale a c) = (c:ℝ) • atLayer d a := by
  unfold atLayer
  rw [← d.scale]
  exact congrArg d.f (Subtype.ext (node_scale U k c x))

theorem at_shift (a : Covers U k x) (j : ℕ) :
    atLayer d (covers_mul a (covers_base U j)) = atLayer d a := by
  rw [at_mul d a (covers_base U j), at_base, mul_one]

theorem at_shift_left (a : Covers U k x) (j : ℕ) :
    atLayer d (covers_mul (covers_base U j) a) = atLayer d a := by
  rw [at_mul d (covers_base U j) a, at_base, one_mul]

theorem at_congr {j : ℕ} (a : Covers U k x) (b : Covers U j y)
    (e : k = j) (p : x = y) : atLayer d a = atLayer d b := by
  subst j y
  rfl

theorem at_match (a : Covers U k x) (b : Covers U k y) (h : atLayer d a = atLayer d b)
    (cancel : ∀ {x y z}, Rel (x+z) (y+z) → Rel x y) :
    ∃ n : ℕ, Rel (x * U^n) (y * U^n) := by
  obtain ⟨v,e⟩ := d.cancel _ _ h
  obtain ⟨j,z,c,rfl⟩ := layer_surj v
  have p (x : Space) (a : Covers U k x) :
      node U (k+j) (x*U^j + z*U^k) = (layer a + layer c).val := by
    rw [node_add,node_shift,add_comm k j,node_shift]
    rfl
  obtain ⟨n,eq⟩ := node_cancel ((p x a).trans ((congrArg Subtype.val e).trans (p y b).symm))
  refine ⟨j+n,cancel (z := z*U^k*U^n) ?_⟩
  rw [add_mul,add_mul,mul_assoc x,mul_assoc y,← pow_add] at eq
  rw [eq]
  exact rel_refl _

theorem at_span (z : A) :
    ∃ (k : ℕ) (x y : Space) (a : Covers U k x) (b : Covers U k y),
      z = atLayer d a - atLayer d b := by
  obtain ⟨x,y,h⟩ := d.span z
  obtain ⟨k,x,a,rfl⟩ := layer_surj x
  obtain ⟨j,y,b,rfl⟩ := layer_surj y
  let c : Covers U (k+j) (y*U^k) := by rw [add_comm]; exact covers_mul b (covers_base U k)
  refine ⟨k+j,_,_,covers_mul a (covers_base U j),c,?_⟩
  rw [at_shift,at_congr d c (covers_mul b (covers_base U k)) (add_comm k j) rfl,at_shift]
  exact h

end TwinPin
#print axioms TwinPin.Frame
#print axioms TwinPin.make_frame
#print axioms TwinPin.atLayer
#print axioms TwinPin.at_add
#print axioms TwinPin.at_mul
#print axioms TwinPin.at_base
#print axioms TwinPin.at_scale
#print axioms TwinPin.at_shift
#print axioms TwinPin.at_shift_left
#print axioms TwinPin.at_congr
#print axioms TwinPin.at_match
#print axioms TwinPin.at_span