import LiftCharacter

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

def divided (c a : ℝ) := (Real.exp (c*a) - 1) / (Real.exp c - 1)

theorem div_monotone {c : ℝ} (hc : c ≠ 0) : StrictMono (divided c) := by
  intro x y h
  rcases hc.lt_or_gt with hn|hp
  · rw [divided,divided,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h hn)) 1)
      (inv_lt_zero.mpr (sub_neg.mpr (Real.exp_lt_one_iff.mpr hn)))
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp)) 1)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))

theorem div_nonzero {c : ℝ} (hc : c ≠ 0) : Real.exp c - 1 ≠ 0 :=
  sub_ne_zero.mpr (fun e => hc (Real.exp_injective (e.trans Real.exp_zero.symm)))

theorem div_exp {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    1 + (Real.exp c-1) * divided c a = Real.exp (c*a) := by
  rw [divided,mul_div_cancel₀ _ (div_nonzero hc),add_sub_cancel]

def exponential {f : States T → ℝ} (hf : Stable X f) {c : ℝ} (hc : c ≠ 0)
    (he : AffineRule (fun Y => Real.exp (c * f Y))) : Scale X where
  f := f
  hf := hf
  p := divided c
  d := Real.exp c - 1
  mono := div_monotone hc
  zero := by simp [divided]
  one := by rw [divided,mul_one,div_self (div_nonzero hc)]
  multiplicative a b := by
    apply mul_left_cancel₀ (div_nonzero hc)
    have e := div_exp hc (a+b)
    rw [mul_add,Real.exp_add,← div_exp hc a,← div_exp hc b] at e
    linarith
  pos a := (Real.exp_pos _).trans_eq (div_exp hc a).symm
  affine := by
    intro p hp A B
    have e := he p hp A B
    dsimp only at e ⊢
    unfold divided
    rw [e]
    ring

def linear {f : States T → ℝ} (hf : Stable X f)
    (he : AffineRule f) : Scale X where
  f := f
  hf := hf
  p := id
  d := 0
  mono := strictMono_id
  zero := rfl
  one := rfl
  multiplicative a b := by simp
  pos a := by simp
  affine := he

def scalar [Fintype T] (s : Scale X) (x : ℝ) : ℝ :=
  if h : 0 < x then H s (state (weight T x h)) else 0

variable [Fintype T]

theorem scalar_shift (s : Scale X) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    scalar s (p+q) = scalar s p + scalar s q := by
  rcases hp.eq_or_lt with e|a
  · rw [← e,zero_add]
    simp [scalar]
  rcases hq.eq_or_lt with e|b
  · rw [← e,add_zero]
    simp [scalar]
  simp only [scalar,dite_eq_left a,dite_eq_left b,dite_eq_left (add_pos a b)]
  rw [scalar_sum T a b,H_sum]

theorem scalar_inc (s : Scale X) {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) :
    scalar s p ≤ scalar s q := by
  rw [← sub_add_cancel q p,scalar_shift s (sub_nonneg.mpr hq) hp]
  apply le_add_of_nonneg_left
  rw [scalar]
  split
  · exact (H_pos s _).le
  exact le_rfl

theorem scalar_nat (s : Scale X) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    scalar s (n*p) = n * scalar s p := by
  induction n with
  | zero => simp [scalar]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,scalar_shift s (by positivity) hp,ih,add_mul,one_mul]

theorem H_scalar (s : Scale X) {p : ℝ} (hp : 0 < p) :
    H s (state (weight T p hp)) = p := by
  have h : scalar s 1 = 1 := by rw [scalar,dite_eq_left one_pos,weight_one,H_one]
  have q : scalar s p = 1*p := by
    refine slope_eq hp.le zero_le_one ?_ ?_
    · intro m n le
      have g := scalar_inc s (p := (m:ℝ)*p) (by positivity)
        (show (m:ℝ)*p ≤ n*1 by simpa using le)
      rwa [scalar_nat s hp.le,scalar_nat s zero_le_one,h] at g
    intro m n le
    have g := scalar_inc s (p := (n:ℝ)*1) (by positivity)
      (show (n:ℝ)*1 ≤ m*p by simpa using le)
    rwa [scalar_nat s hp.le,scalar_nat s zero_le_one,h] at g
  rwa [scalar,dite_eq_left hp,one_mul] at q

theorem real_character {f : States T → ℝ} (hf : Stable X f)
    {c : ℝ} (hc : c ≠ 0) (he : AffineRule (fun A => Real.exp (c * f A))) :
    ∃ F : System T → ℝ, (∀ A, 0 < F A) ∧ F 1 = 1 ∧
      (∀ A B, F (A+B) = F A + F B) ∧ (∀ A B, F (A*B) = F A * F B) ∧
      (∀ Y : States T, F (mass Y) = Real.exp (c*f Y)) ∧
      (0 < c → ∀ A B, reaches A B → F A ≤ F B) ∧
      (c < 0 → ∀ A B, reaches A B → F B ≤ F A) ∧
      (∀ p (hp : 0 < p), F (state (weight T p hp)) = p) := by
  let s := exponential hf hc he
  refine ⟨H s,H_pos s,H_one s,H_sum s,H_prod s,fun Y => ?_,fun h _ _ g => ?_,
    fun h _ _ g => ?_,fun _ hp => H_scalar s hp⟩
  · exact (H_record s Y).trans (div_exp hc _)
  · exact H_increasing s (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)) g
  · exact H_decreasing s (sub_neg.mpr (Real.exp_lt_one_iff.mpr h)) g

theorem H_balanced {s : Scale X} (hd : s.d = 0) {A B : System T}
    (e : totalMass A = totalMass B) : H s A = H s B := by
  have hk : density A = density B := ray_eq e
  simp only [H_split s A,H_split s B,J,hd,hk,zero_mul]

end PacketSystems.Lift
