import TwinPinRead
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
variable (d : Frame U A) (nu : N U)

theorem trace_level (ne : U ≠ 1) (i : Fin 2) (D : A →ₗ[ℝ] ℝ)
    (du : D (shift d nu) = -(1/2))
    (hd : ∀ a b, D (a * b) = d.ν i a * D b + D a * d.ν i b)
    (hk : ∀ v ∈ ordered d, 0 ≤ D v.val) :
    ∃ f : Space →+ ℝ, (∀ a b, f (a*b) = mass i a * f b + f a * mass i b) ∧
      (∀ (c : ℝ≥0) x, f (c • x) = (c:ℝ) * f x) ∧
      (∀ {x y : Space}, Rel x y → f y ≤ f x) ∧ f U = 1/2 ∧
      ∀ {k x} (a : Covers U k x), f x = D (atLayer d a) + (k:ℝ)/2 * mass i x := by
  have en : d.ν i (shift d nu) = 1 := (d.eval i (cover_one nu 1)).trans (map_one _)
  obtain ⟨f,s,e⟩ := add_level d nu ne _ (level_tangent_shift _ D _ en du hd)
  have val {k x} (a : Covers U k x) : f x = D (atLayer d a) + (k:ℝ)/2 * mass i x := by
    rw [e a,level_tangent_eq,atLayer,d.eval]
  refine ⟨f,?_,s,?_,?_,val⟩
  · intro x y
    obtain ⟨k,a⟩ := cover_all nu ne x
    obtain ⟨j,b⟩ := cover_all nu ne y
    rw [e (covers_mul a b), e a, e b,at_mul d a b,level_tangent_mul _ _ hd,
      atLayer,atLayer,d.eval,d.eval]
  · intro x y r
    obtain ⟨k,a,b⟩ := cover_common nu ne x y
    have p := valid d a b r
    have g : 0 ≤ D (atLayer d a - atLayer d b) := hk ⟨_,in_slice d p⟩ p
    rw [map_sub] at g
    rw [val a,val b,mass_eq i r]
    exact add_le_add_left (sub_nonneg.mp g) _
  · have q := e (covers_base U 1)
    rw [at_base,pow_one,level_tangent_unit _ _ hd] at q
    exact q

theorem read_diff (ne : U ≠ 1) {ρ : A →ₐ[ℝ] ℝ} (p : 0 < ρ (shift d nu))
    {f : Space →+* ℝ} (e : ∀ {k x} (a : Covers U k x), f x = ρ (atLayer d a) / ρ (shift d nu)^k)
    {x y : Space} (h : Rel x y) :
    ∃ v ∈ ordered d, ∃ c : ℝ, 0 < c ∧ f x - f y = ρ v.val / c := by
  obtain ⟨k,a,b⟩ := cover_common nu ne x y
  have t := valid d a b h
  refine ⟨⟨_,in_slice d t⟩,t,_,pow_pos p k,?_⟩
  change _ = ρ (atLayer d a - atLayer d b) / _
  rw [e a,e b,map_sub,sub_div]

def Split (U x : Space) := ∃ c : ℝ≥0, 0 < c ∧ c < 1 ∧
    Rel x (c • U + (1-c) • (1:Space))

def Pass (U x y : Space) : Prop :=
  (∀ f : Space →+* ℝ, (∀ x, 0 ≤ f x) → (∀ {x y : Space}, Rel x y → f y ≤ f x) →
    1 < f U → f y ≤ f x) ∧
  (∀ f : Space →+* ℝ, (∀ x, 0 ≤ f x) → (∀ {x y : Space}, Rel x y → f x ≤ f y) →
    f U < 1 → f x ≤ f y) ∧
  (∀ (i : Fin 2) (f : Space →+ ℝ),
    (∀ a b, f (a*b) = mass i a * f b + f a * mass i b) →
    (∀ (c : ℝ≥0) x, f (c • x) = (c:ℝ) * f x) →
    (∀ {x y : Space}, Rel x y → f y ≤ f x) → 0 < f U → f y ≤ f x)

theorem strict_gain (hx : Split U x) {ρ : A →ₐ[ℝ] ℝ}
    (a : Covers U 1 x)
    (le : ∀ v ∈ ordered d, 0 ≤ ρ v.val) (b : ρ (shift d nu) < 1) :
    ρ (shift d nu) < ρ (atLayer d a) := by
  obtain ⟨c,pc,lc,g⟩ := hx
  have u : Covers U 1 U := covered (by rw [pow_one]; exact rel_refl _)
  have q := valid d a (covers_add (covers_scale u c) (covers_scale (cover_one nu 1) (1-c))) g
  have t := le ⟨_,in_slice d q⟩ q
  change 0 ≤ ρ (atLayer d a - atLayer d (covers_add (covers_scale u c)
    (covers_scale (cover_one nu 1) (1-c)))) at t
  rw [map_sub,at_add d (covers_scale u c) (covers_scale (cover_one nu 1) (1-c)),
    at_scale d u c,at_scale d (cover_one nu 1) (1-c), at_congr d u (covers_base U 1) rfl
      (pow_one U).symm, at_base,map_add,map_smul,map_smul,map_one,
    smul_eq_mul,smul_eq_mul,NNReal.coe_sub lc.le,NNReal.coe_one,mul_one] at t
  change 0 ≤ ρ (atLayer d a) - ((c:ℝ) + (1-(c:ℝ))*ρ (shift d nu)) at t
  nlinarith [NNReal.coe_pos.mpr pc]

end TwinPin
#print axioms TwinPin.trace_level
#print axioms TwinPin.read_diff
#print axioms TwinPin.Split
#print axioms TwinPin.Pass
#print axioms TwinPin.strict_gain