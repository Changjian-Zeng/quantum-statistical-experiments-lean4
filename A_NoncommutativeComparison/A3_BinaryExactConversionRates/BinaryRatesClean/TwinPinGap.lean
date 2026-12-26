import TwinPinTests
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
variable (d : Frame U A) (nu : N U)

theorem strict_loss (hx : Split U x) {ρ : A →ₐ[ℝ] ℝ}
    (a : Covers U 1 x)
    (le : ∀ v ∈ ordered d, ρ v.val ≤ 0) (b : 1 < ρ (shift d nu)) :
    ρ (atLayer d a) < ρ (shift d nu) := by
  obtain ⟨c,pc,lc,g⟩ := hx
  have u : Covers U 1 U := covered (by rw [pow_one]; exact rel_refl _)
  have q := valid d a (covers_add (covers_scale u c) (covers_scale (cover_one nu 1) (1-c))) g
  have t := le ⟨_,in_slice d q⟩ q
  change ρ (atLayer d a - atLayer d (covers_add (covers_scale u c)
    (covers_scale (cover_one nu 1) (1-c)))) ≤ 0 at t
  rw [map_sub,at_add d (covers_scale u c) (covers_scale (cover_one nu 1) (1-c)),
    at_scale d u c,at_scale d (cover_one nu 1) (1-c), at_congr d u (covers_base U 1) rfl
      (pow_one U).symm, at_base,map_add,map_smul,map_smul,map_one,
    smul_eq_mul,smul_eq_mul,NNReal.coe_sub lc.le,NNReal.coe_one,mul_one] at t
  change ρ (atLayer d a) - ((c:ℝ) + (1-(c:ℝ))*ρ (shift d nu)) ≤ 0 at t
  nlinarith [NNReal.coe_pos.mpr pc]

theorem strict_trace (hx : Split U x) {i : Fin 2} {f : Space →+ ℝ}
    (mul : ∀ a b, f (a*b) = mass i a * f b + f a * mass i b)
    (scale : ∀ (c : ℝ≥0) x, f (c • x) = (c:ℝ) * f x)
    (mono : ∀ {x y : Space}, Rel x y → f y ≤ f x)
    (p : 0 < f U) : 0 < f x := by
  have t := mul 1 1
  rw [one_mul,map_one (mass i)] at t
  have z : f 1 = 0 := by linarith
  obtain ⟨c,pc,_,g⟩ := hx
  have h := mono g
  rw [map_add,scale,scale,z,mul_zero,add_zero] at h
  exact (mul_pos (NNReal.coe_pos.mpr pc) p).trans_le h

theorem cover_pow (a : Covers U 1 x) (n : ℕ) : Covers U n (x^n) := by
  induction n with
  | zero => simpa using covers_base U 0
  | succ n ih =>
    rw [pow_succ]
    exact covers_mul ih a

theorem at_pow (a : Covers U 1 x) (n : ℕ) :
    atLayer d (cover_pow a n) = (atLayer d a)^n := by
  induction n with
  | zero =>
    rw [at_congr d (cover_pow a 0) (covers_base U 0) rfl (by simp), at_base,pow_zero]
  | succ n ih =>
    rw [at_congr d (cover_pow a (n+1)) (covers_mul (cover_pow a n) a) rfl (pow_succ _ _),
      at_mul d (cover_pow a n) a,ih,pow_succ]

theorem lift_pow (nu : N U) (a : Covers U 1 x) (m : ℕ) : Covers U (m+1) (x^m) :=
  cover_more nu (cover_pow a m) (Nat.le_succ _)

theorem shift_pow (a : Covers U 1 x) (m : ℕ) :
    atLayer d (lift_pow nu a m) = (atLayer d a)^m * shift d nu := by
  rw [at_congr d (lift_pow nu a m) (covers_mul (cover_pow a m) (cover_one nu 1)) rfl
    (mul_one _).symm, at_mul d (cover_pow a m) (cover_one nu 1),at_pow d a]
  rfl

def gap (nu : N U) (a : Covers U 1 x) (b : Covers U 1 y) (m : ℕ) :=
  atLayer d (cover_pow a (m+1)) - atLayer d (lift_pow nu b m)

theorem gap_slice (a : Covers U 1 x) (b : Covers U 1 y) (hx : N x) (hy : N y) (m : ℕ) :
    gap d nu a b m ∈ slice d := by
  have e (i : Fin 2) : d.ν i (gap d nu a b m) = 0 := by
    unfold gap atLayer
    rw [map_sub,d.eval,d.eval,norm_pow hx _ i,norm_pow hy _ i,sub_self]
  exact ⟨e 0,e 1⟩

theorem gap_read (a : Covers U 1 x) (b : Covers U 1 y) (m : ℕ) (ρ : A →ₐ[ℝ] ℝ) :
    ρ (gap d nu a b m) = ρ (atLayer d a)^(m+1) - ρ (atLayer d b)^m * ρ (shift d nu) := by
  rw [gap,at_pow d a,shift_pow d nu b,map_sub,map_mul,map_pow,map_pow]

theorem gap_trace (a : Covers U 1 x) (b : Covers U 1 y) (hx : N x) (hy : N y) (m : ℕ)
    (i : Fin 2) (D : A →ₗ[ℝ] ℝ)
    (hd : ∀ a b, D (a * b) = d.ν i a * D b + D a * d.ν i b) :
    D (gap d nu a b m) = (m+1:ℝ) * D (atLayer d a) - (m * D (atLayer d b) + D (shift d nu)) := by
  have one := hd 1 1
  rw [one_mul,map_one (d.ν i)] at one
  have pow (u : A) (h : d.ν i u = 1) (n : ℕ) : D (u^n) = n * D u := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; linarith
    | succ n ih =>
      rw [pow_succ,hd,map_pow (d.ν i),h,one_pow,ih,Nat.cast_succ]
      ring
  have p : d.ν i (atLayer d a) = 1 := (d.eval i a).trans (hx i)
  have q : d.ν i (atLayer d b) = 1 := (d.eval i b).trans (hy i)
  have t : d.ν i (shift d nu) = 1 := (d.eval i (cover_one nu 1)).trans (map_one _)
  rw [gap,at_pow d a,shift_pow d nu b,map_sub,hd,map_pow (d.ν i),q,one_pow,t,pow _ p,pow _ q,Nat.cast_succ]
  ring

end TwinPin
#print axioms TwinPin.strict_loss
#print axioms TwinPin.strict_trace
#print axioms TwinPin.cover_pow
#print axioms TwinPin.at_pow
#print axioms TwinPin.lift_pow
#print axioms TwinPin.shift_pow
#print axioms TwinPin.gap
#print axioms TwinPin.gap_slice
#print axioms TwinPin.gap_read
#print axioms TwinPin.gap_trace