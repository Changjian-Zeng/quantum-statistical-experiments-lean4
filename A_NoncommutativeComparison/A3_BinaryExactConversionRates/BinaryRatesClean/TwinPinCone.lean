import TwinPinFrame
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
variable (d : Frame U A)

def good (z : A) : Prop :=
  ∃ (k : ℕ) (x y : Space) (a : Covers U k x) (b : Covers U k y),
    Rel x y ∧ z = atLayer d a - atLayer d b

theorem valid (a : Covers U k x) (b : Covers U k y) (h : Rel x y) :
    good d (atLayer d a - atLayer d b) := ⟨k,x,y,a,b,h,rfl⟩

theorem good_zero : good d 0 := by
  simpa using valid d (covers_base U 0) (covers_base U 0) (rel_refl _)

theorem good_add {u v : A} (p : good d u) (q : good d v) : good d (u+v) := by
  obtain ⟨k,x,y,a,b,h,rfl⟩ := p
  obtain ⟨j,z,t,c,e,g,rfl⟩ := q
  have c' : Covers U (k+j) (z*U^k) := by rw [add_comm]; exact covers_mul c (covers_base U k)
  have e' : Covers U (k+j) (t*U^k) := by rw [add_comm]; exact covers_mul e (covers_base U k)
  have f := covers_mul a (covers_base U j)
  have l := covers_mul b (covers_base U j)
  have r := valid d (covers_add f c') (covers_add l e') (rel_add (rel_mul h _) (rel_mul g _))
  rw [at_add d f c',at_add d l e',at_congr d c' (covers_mul c (covers_base U k)) (add_comm _ _) rfl,
    at_congr d e' (covers_mul e (covers_base U k)) (add_comm _ _) rfl,
    at_shift d c k,at_shift d e k] at r
  rw [at_shift d a j,at_shift d b j] at r
  convert r using 1
  abel

theorem good_smul {v : A} {t : ℝ} (p : 0 ≤ t) (q : good d v) : good d (t • v) := by
  obtain ⟨k,x,y,a,b,h,rfl⟩ := q
  let r : ℝ≥0 := ⟨t,p⟩
  have e := valid d (covers_scale a r) (covers_scale b r) (rel_smul h r)
  rw [at_scale d a r, at_scale d b r, ← smul_sub] at e
  exact e

theorem good_mul {v : A} (p : good d v) (a : Covers U k x) :
    good d (v * atLayer d a) := by
  obtain ⟨j,z,t,c,e,g,rfl⟩ := p
  rw [sub_mul,← at_mul d c a,← at_mul d e a]
  exact valid d _ _ (rel_mul g x)

theorem good_rel (a : Covers U k x) (b : Covers U k y)
    (h : good d (atLayer d a - atLayer d b))
    (cancel : ∀ {x y z}, Rel (x+z) (y+z) → Rel x y) :
    ∃ n : ℕ, Rel (x * U^n) (y * U^n) := by
  obtain ⟨j,z,t,c,e,g,eq⟩ := h
  have c' : Covers U (k+j) (z*U^k) := by rw [add_comm]; exact covers_mul c (covers_base U k)
  have e' : Covers U (k+j) (t*U^k) := by rw [add_comm]; exact covers_mul e (covers_base U k)
  have f := covers_mul a (covers_base U j)
  have l := covers_mul b (covers_base U j)
  have s : atLayer d (covers_add f e') = atLayer d (covers_add l c') := by
    rw [at_add d f e',at_add d l c',at_congr d c' (covers_mul c (covers_base U k)) (add_comm _ _) rfl,
      at_congr d e' (covers_mul e (covers_base U k)) (add_comm _ _) rfl,at_shift d c k,at_shift d e k]
    rw [at_shift d a j,at_shift d b j,add_comm (atLayer d b)]
    exact sub_eq_sub_iff_add_eq_add.mp eq
  obtain ⟨n,p⟩ := at_match d _ _ s cancel
  rw [add_mul,add_mul,mul_assoc x,mul_assoc y,← pow_add] at p
  exact ⟨j+n,cancel (rel_trans p (rel_add (rel_refl _) (rel_mul (rel_mul g _) _)))⟩

def slice := twin (d.ν 0) (d.ν 1)

def ordered : Set (slice d) := {v | good d v.val}

def positive : Set A := Set.range d.f

theorem in_slice {v : A} (h : good d v) : v ∈ slice d := by
  obtain ⟨k,x,y,a,b,r,rfl⟩ := h
  have eq (i : Fin 2) : d.ν i (atLayer d a - atLayer d b) = 0 := by
    rw [map_sub,atLayer,atLayer,d.eval,d.eval,mass_eq i r,sub_self]
  exact ⟨eq 0,eq 1⟩

theorem twin_cones : TwinCone (d.ν 0) (d.ν 1) (positive d) (ordered d) := by
  refine ⟨⟨0,map_zero _⟩,⟨1,map_one _⟩,?_,?_,?_,?_⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,map_add _ a b⟩
  · rintro c _ p ⟨a,rfl⟩
    exact ⟨c.toNNReal • a,by rw [d.scale,Real.coe_toNNReal _ p]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,map_mul _ a b⟩
  · rintro _ ⟨a,rfl⟩ v hv
    obtain ⟨k,x,p,rfl⟩ := layer_surj a
    change good d (d.f (layer p) * v.val)
    rw [mul_comm]
    exact good_mul d hv p

end TwinPin
#print axioms TwinPin.good
#print axioms TwinPin.valid
#print axioms TwinPin.good_zero
#print axioms TwinPin.good_add
#print axioms TwinPin.good_smul
#print axioms TwinPin.good_mul
#print axioms TwinPin.good_rel
#print axioms TwinPin.slice
#print axioms TwinPin.ordered
#print axioms TwinPin.positive
#print axioms TwinPin.in_slice
#print axioms TwinPin.twin_cones