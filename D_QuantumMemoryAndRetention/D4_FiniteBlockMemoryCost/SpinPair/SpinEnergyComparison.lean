import SpinDelivery
import QuantumCommon.EnergyShift
import QuantumCommon.EnergySize

noncomputable section
namespace SpinGrouped
open Matrix BlockDiagMemory QuantumCommon Real
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 900000

variable {n m : ℕ} {p δ L a : ℝ}

def rate (p : ℝ) (x : spinSpace n) :=
  (n:ℝ)*spinDiv ((x.1.val:ℝ)/n) p + spinSlope p * (x.2.val:ℝ)

def central (x : spinSpace n) := spinWeight ((x.1.val:ℝ)/n) n x.1.val 0

theorem central_pos (hn : 0 < n) (x : spinSpace n) : 0 < central x := by
  have hb : 2*x.1.val ≤ n := by omega
  have lt : (x.1.val:ℝ)/n < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (show x.1.val < n by omega))
  unfold central spinWeight
  simp only [Nat.add_zero,Nat.sub_zero]
  apply mul_pos (mul_pos (spin_mult_pos hb) (pow_pos (sub_pos.mpr lt) _))
  by_cases e : x.1.val = 0
  · rw [e,pow_zero]
    exact zero_lt_one
  · exact pow_pos (div_pos (by exact_mod_cast (Nat.pos_of_ne_zero e)) (by positivity)) _

theorem central_upper (hn : 0 < n) (x : spinSpace n) : central x ≤ 1 := by
  let r := (x.1.val:ℝ)/n
  let y : spinSpace n := ⟨x.1,0⟩
  have lt : r < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (show x.1.val < n by omega))
  have h := spin_record_state n (show 0 ≤ r by unfold r; positivity) lt.le
  have tr : ∑ i : spinSpace n, weight r i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simpa only [spinRecord,trace_diagonal,weight] using h.2
  change weight r y ≤ 1
  rw [← tr]
  exact Finset.single_le_sum (f := weight r) (fun i _ =>
    Complex.zero_le_real.mp (show 0 ≤ (weight r i:ℂ) by
      simpa [weight,spinRecord] using (show 0 ≤ spinRecord r n i i from h.1.diag_nonneg))) (Finset.mem_univ y)

theorem weight_eq (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (x : spinSpace n) :
    weight p x = exp (-rate p x) * central x := by
  have hb : 2*x.1.val ≤ n := by omega
  have hs := spin_energy_shift hp hq hn hb
  unfold spinEnergy at hs
  have h : log (spinWeight p n x.1.val 0) =
      -(n:ℝ)*spinDiv ((x.1.val:ℝ)/n) p + log (central x) := by
    unfold central
    linarith
  rw [weight,spin_weight_exp hp hq hb (show x.2.val ≤ n-2*x.1.val by omega),
    ← exp_log (spin_weight_pos hp hq hb (Nat.zero_le _)),h,exp_add,exp_log (central_pos hn x),
    rate,neg_add,exp_add,neg_mul,neg_mul]
  ring

theorem weight_upper (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (x : spinSpace n) :
    weight p x ≤ exp (-rate p x) := by
  rw [weight_eq hp hq hn x]
  exact mul_le_of_le_one_right (exp_pos _).le (central_upper hn x)

theorem standard_cutoff {I : Type} {u : I ↪ spinSpace n}
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (h : ∀ x, rate p x ≤ (n:ℝ)*L + 4*log ((n:ℝ)+1) → x ∈ Set.range u) :
    Keeps p (exp (-(n:ℝ)*L)) u := by
  intro x hx
  have lt := lt_of_not_ge (fun he => hx (h x he))
  have pos : 0 < (n:ℝ)+1 := by positivity
  have z : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  have e : ((n:ℝ)+1)^2 = exp (2*log ((n:ℝ)+1)) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log pos]
  refine (weight_upper hp hq hn x).trans ?_
  rw [e,← exp_sub,exp_le_exp]
  linarith

def Interior (a : ℝ) (x : spinSpace n) : Prop :=
  0 < x.1.val ∧ a ≤ (x.1.val:ℝ)/n ∧ (x.1.val:ℝ)/n ≤ 1/2-a

theorem central_bounds {x : spinSpace n} (ha : 0 < a) (h : Interior a x) :
    spinLower a ≤ √(n:ℝ) * central x ∧ √(n:ℝ) * central x ≤ spinUpper a :=
  spin_size ha h.1 (by omega) h.2.1 h.2.2

theorem weight_ratio {x : spinSpace n} {y : spinSpace m} {g : ℝ}
    (hp : 0 < p) (hq : p < 1/2) (ha : 0 < a) (hm : m ≤ n)
    (hx : Interior a x) (hy : Interior a y) (gap : g ≤ rate p x - rate p y) :
    weight p x ≤ (spinUpper a / spinLower a * exp (-g)) * weight p y := by
  have mb := hy.1
  have h₀ : 0 < m := by omega
  have n₀ : 0 < n := by omega
  have lo := spin_lower_pos ha
  have up := spin_upper_pos ha
  have e : central x ≤ spinUpper a / spinLower a * central y := by
    have h₁ := (central_bounds ha hx).2
    have h₂ := (central_bounds ha hy).1
    have h₃ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)) (central_pos h₀ y).le
    apply le_of_mul_le_mul_left _ (show 0 < √(n:ℝ) by positivity)
    rw [mul_left_comm]
    exact h₁.trans ((div_mul_cancel₀ _ lo.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (h₂.trans h₃) (div_pos up lo).le))
  rw [weight_eq hp hq n₀ x,weight_eq hp hq h₀ y]
  have h₄ : exp (-rate p x) ≤ exp (-g) * exp (-rate p y) := by
    rw [← exp_add,exp_le_exp]
    linarith
  exact (mul_le_mul h₄ e (central_pos n₀ x).le (by positivity)).trans_eq (by ring)

end SpinGrouped
