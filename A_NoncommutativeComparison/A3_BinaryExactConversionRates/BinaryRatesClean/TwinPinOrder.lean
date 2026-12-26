import TwinPinCone
import PairPinLabel
import PairPinCancel
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
theorem reduce_mass (x : Space) (c : ℝ≥0) (e : ∀ i, mass i x = c) : Rel x (c • (1:Space)) := by
  by_cases p : x = 0
  · have h := e 0
    rw [p,map_zero] at h
    have h' : c = 0 := NNReal.eq h.symm
    rw [p,h',zero_smul]
    exact rel_refl _
  have h := forget x p
  have pc : 0 < c := NNReal.coe_pos.mp ((mass_pos 0 p).trans_eq (e 0))
  rw [← label_diag pc]
  convert h using 2
  all_goals exact (e _).symm

theorem norm_pow (h : N U) (k : ℕ) : N (U^k) := fun i => by rw [map_pow,h i,one_pow]

theorem cover_one (h : N U) (k : ℕ) : Covers U k 1 :=
  covered (forget_unit (norm_pow h k))

theorem cover_top (h : N U) (a : Covers U k x) (p : ∀ i, mass i x = mass i y) :
    ∃ r : ℝ≥0, Rel (r • U^k + y) (r • (1:Space) + x) := by
  obtain ⟨r,z,g⟩ := a
  refine ⟨r,rel_trans (rel_add g (rel_refl y)) ?_⟩
  rw [add_assoc, add_comm x]
  refine rel_add (reduce_mass _ r ?_) (rel_refl _)
  intro i
  have e := mass_eq i g
  rw [mass_scale,norm_pow h k i,mul_one,map_add,p] at e
  rw [map_add,add_comm,e]

variable (d : Frame U A) (nu : N U)

def shift (nu : N U) := atLayer d (cover_one nu 1)

theorem shift_power (k : ℕ) : atLayer d (cover_one nu k) = shift d nu ^ k := by
  induction k with
  | zero =>
    rw [pow_zero,at_congr d _ (covers_base U 0) rfl (pow_zero U).symm,at_base]
  | succ n ih =>
    rw [at_congr d (cover_one nu (n+1)) (covers_mul (cover_one nu n) (cover_one nu 1))
      rfl (one_mul _).symm,at_mul d (cover_one nu n) (cover_one nu 1),ih,pow_succ]
    rfl

theorem good_shift (k : ℕ) : good d (1 - shift d nu ^ k) := by
  rw [← shift_power d nu k,← at_base d k]
  exact valid d (covers_base U k) (cover_one nu k) (forget_unit (norm_pow nu k))

theorem good_unit : good d (1 - shift d nu) := by simpa using good_shift d nu 1

theorem shift_bound_aux {a : ℝ≥0} (p : 0 < a)
    (h : Rel (U^3 + a • (1:Space)) ((1+a) • U)) :
    ∃ c : ℝ, 0 ≤ c ∧ good d (c • (1 - shift d nu ^ 2) - (1 - shift d nu ^ 3)) := by
  let u := shift d nu
  let cu : Covers U 1 U := covered (by rw [pow_one]; exact rel_refl _)
  have e : atLayer d cu = 1 := by
    rw [at_congr d cu (covers_base U 1) rfl (pow_one _).symm,at_base]
  have m : Covers U 3 U := by
    have g := covers_mul cu (cover_one nu 2)
    rwa [mul_one] at g
  have em : atLayer d m = u^2 := by
    rw [at_congr d m (covers_mul cu (cover_one nu 2)) rfl (mul_one _).symm,
      at_mul d cu (cover_one nu 2),e,one_mul,shift_power]
  have g := valid d (covers_add (covers_base U 3) (covers_scale (cover_one nu 3) a))
    (covers_scale m (1+a)) h
  rw [at_add d (covers_base U 3) (covers_scale (cover_one nu 3) a),at_base,
    at_scale d (cover_one nu 3) a, shift_power d nu 3,at_scale d m (1+a),em,
    NNReal.coe_add,NNReal.coe_one] at g
  have pa := NNReal.coe_pos.mpr p
  refine ⟨(1+a)/(a:ℝ),by positivity,?_⟩
  have j := good_smul d (inv_nonneg.mpr pa.le) g
  convert j using 1
  unfold u
  rw [div_eq_inv_mul, ← smul_smul]
  rw [← inv_smul_smul₀ pa.ne' ((1:A) - shift d nu ^ 3), ← smul_sub]
  congr 1
  module

end TwinPin
#print axioms TwinPin.reduce_mass
#print axioms TwinPin.norm_pow
#print axioms TwinPin.cover_one
#print axioms TwinPin.cover_top
#print axioms TwinPin.shift
#print axioms TwinPin.shift_power
#print axioms TwinPin.good_shift
#print axioms TwinPin.good_unit
#print axioms TwinPin.shift_bound_aux