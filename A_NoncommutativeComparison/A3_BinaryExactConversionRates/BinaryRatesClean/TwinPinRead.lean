import TwinPinBound
import BinaryPinSupply
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
theorem cover_all (nu : N U) (ne : U ≠ 1) (x : Space) : ∃ k, Covers U k x := by
  let r := 1 + |mass 0 x| + |mass 1 x|
  have p : 0 < r := by unfold r; positivity
  have p₀ : 0 < r - mass 0 x := by
    unfold r
    linarith [le_abs_self (mass 0 x),abs_nonneg (mass 1 x)]
  have p₁ : 0 < r - mass 1 x := by
    unfold r
    linarith [le_abs_self (mass 1 x),abs_nonneg (mass 0 x)]
  let z := label _ _ p₀ p₁
  let t : ℝ≥0 := ⟨r,p.le⟩
  have pt : 0 < t := NNReal.coe_pos.mp p
  have h : N (t⁻¹ • (x+z)) := by
    intro i
    rw [mass_scale,map_add,NNReal.coe_inv]
    change r⁻¹ * _ = _
    unfold z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [label_zero,add_sub_cancel,inv_mul_cancel₀ p.ne']
    · rw [label_one,add_sub_cancel,inv_mul_cancel₀ p.ne']
  obtain ⟨k,g⟩ := pair_supply nu ne h
  exact ⟨k,t,z,by simpa only [smul_smul,mul_inv_cancel₀ pt.ne',one_smul] using rel_smul g t⟩

theorem cover_more (nu : N U) (a : Covers U k x) (e : k ≤ j) : Covers U j x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
  simpa using covers_mul a (cover_one nu n)

theorem cover_common (nu : N U) (ne : U ≠ 1) (x y : Space) :
    ∃ k, Covers U k x ∧ Covers U k y := by
  obtain ⟨k,a⟩ := cover_all nu ne x
  obtain ⟨j,b⟩ := cover_all nu ne y
  exact ⟨max k j, cover_more nu a (le_max_left _ _),cover_more nu b (le_max_right _ _)⟩

variable (d : Frame U A) (nu : N U)

theorem add_level (ne : U ≠ 1) (F : ℕ → A →ₗ[ℝ] ℝ)
    (g : ∀ k x, F (k+1) (shift d nu * x) = F k x) :
    ∃ f : Space →+ ℝ, (∀ (c : ℝ≥0) x, f (c • x) = (c:ℝ) * f x) ∧
      ∀ {k x} (a : Covers U k x), f x = F k (atLayer d a) := by
  choose n a using cover_all nu ne
  let f (x : Space) := F (n x) (atLayer d (a x))
  have eq {k j : ℕ} {x : Space} (b : Covers U k x) (c : Covers U j x) (le : k ≤ j) :
      F j (atLayer d c) = F k (atLayer d b) := by
    induction le with
    | refl => rfl
    | @step i hi ih =>
      let p := cover_more nu b hi
      rw [at_congr d c (covers_mul p (cover_one nu 1)) rfl (mul_one _).symm,at_mul d p (cover_one nu 1),
        mul_comm]
      exact (g i _).trans (ih p)
  have ev {k x} (b : Covers U k x) : f x = F k (atLayer d b) := by
    rcases le_total k (n x) with h|h
    · exact eq b (a x) h
    · exact (eq (a x) b h).symm
  have add (x y) : f (x+y) = f x + f y := by
    obtain ⟨k,b,c⟩ := cover_common nu ne x y
    rw [ev (covers_add b c), ev b, ev c, at_add d b c,map_add]
  refine ⟨AddMonoidHom.mk' f add, ?_, fun b => ev b⟩
  intro c x
  change f (c • x) = (c:ℝ) * f x
  rw [ev (covers_scale (a x) c),ev (a x),at_scale d (a x) c,map_smul,smul_eq_mul]

theorem read_level (ne : U ≠ 1) (ρ : A →ₐ[ℝ] ℝ) (p : 0 < ρ (shift d nu))
    (pos : ∀ a ∈ positive d, 0 ≤ ρ a) :
    ∃ f : Space →+* ℝ, (∀ x, 0 ≤ f x) ∧ f U = (ρ (shift d nu))⁻¹ ∧
      ∀ {k x} (a : Covers U k x), f x = ρ (atLayer d a) / (ρ (shift d nu))^k := by
  obtain ⟨h,_,e⟩ := add_level d nu ne _ (level_read_shift ρ _ p.ne')
  have one := e (covers_base U 0)
  rw [at_base,pow_zero,level_read_eq,map_one ρ,pow_zero,div_one] at one
  have mul (x y : Space) : h (x*y) = h x * h y := by
    obtain ⟨k,a⟩ := cover_all nu ne x
    obtain ⟨j,b⟩ := cover_all nu ne y
    rw [e (covers_mul a b),e a,e b,at_mul d a b,level_read_mul]
  refine ⟨{h with map_one' := one, map_mul' := mul},?_,?_,fun a => (e a).trans (level_read_eq ..)⟩
  · intro x
    obtain ⟨k,a⟩ := cover_all nu ne x
    change 0 ≤ h x
    rw [e a,level_read_eq]
    exact div_nonneg (pos _ ⟨layer a,rfl⟩) (pow_nonneg p.le _)
  · have q := e (covers_base U 1)
    rw [at_base,pow_one,level_read_unit] at q
    exact q

end TwinPin
#print axioms TwinPin.cover_all
#print axioms TwinPin.cover_more
#print axioms TwinPin.cover_common
#print axioms TwinPin.add_level
#print axioms TwinPin.read_level