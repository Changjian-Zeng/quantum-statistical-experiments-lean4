import ExponentTest

noncomputable section
namespace AngleExponent
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s P β c b : ℝ}

theorem lower_bound {a M : ℝ} (p : 0 < P)
    (h : ∀ t : ℝ, 0 ≤ t → exp (-t*β) * P ≤ exp (-t*a)*M) : a ≤ β := by
  by_contra! l
  have b := sub_pos.mpr l
  have k : P ≤ M := by simpa using h 0 le_rfl
  let t := (M/P)/(a-β)
  have v := h t (div_nonneg (div_nonneg (p.le.trans k) p.le) b.le)
  have j : M/P < exp (M/P) := lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
  have z := mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp j) (exp_pos (-t*a))
  rw [← mul_assoc,← exp_add,show -t*a + M/P = -t*β from by
    have e : t*(a-β) = M/P := div_mul_cancel₀ _ b.ne'; linarith only [e]] at z
  exact z.not_ge v

theorem interior_bound (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef) (tv : V.trace = 1)
    (l : V ≤ S) (r : V ≤ T) (g : G.PosSemidef) (h : H.PosSemidef) (a : 0 < P)
    (p : 0 < s) (q : s < 1) (bound : Bound X Y S T G H (character (some β)) s P) :
    2 * (1-s) ≤ β := by
  apply lower_bound a (M := (G*V).trace.re + (H*V).trace.re)
  intro t ht
  have e := test_bound hx hy tx ty hv hv tv tv l l r g h p.le q bound
    (exp_pos (-t)) (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) one_pos le_rfl (2*t)
  rw [ite_eq_right p.ne',ite_eq_right p.ne',mul_zero,zero_add,← Real.exp_mul,pow_two,← exp_add,
    ← mul_assoc,← exp_add,show s*(2*t)+(-t + -t) = -t*(2*(1-s)) by ring,
    show (s-1)*(2*t) = -t*(2*(1-s)) by ring,← mul_add] at e
  exact e

theorem positive_bound (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef) (tv : V.trace = 1)
    (l : V ≤ S) (r : V ≤ T) (g : G.PosSemidef) (h : H.PosSemidef) (a : 0 < P)
    (p : 0 < β) (bound : Bound X Y S T G H (character (some β)) 0 P) : 2 ≤ β := by
  apply lower_bound a (M := (G*V).trace.re + (G*V).trace.re)
  intro t ht
  have j : -t*2/β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) p.le
  have e := test_bound hx hy tx ty hv hv tv tv l l r g h le_rfl zero_lt_one bound
    (exp_pos (-t)) (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) (exp_pos _) (exp_le_one_iff.mpr j) 0
  have z : exp (-t)^2 = exp (-t*2) := by rw [pow_two,← exp_add,mul_two]
  rw [ite_eq_left rfl,ite_eq_left rfl,← exp_mul,← exp_mul,div_mul_cancel₀ _ p.ne',z] at e
  rw [mul_add]
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (Complex.nonneg_iff.mp (trace_product g hv)).1 (sub_le_self _ (exp_pos _).le))
    (exp_pos _).le) le_rfl)

theorem nonpositive_bound (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (l : U ≤ S) (r : V ≤ S) (k : V ≤ T) (g : G.PosSemidef) (h : H.PosSemidef)
    (p : β ≤ 0) (bound : Bound X Y S T G H (character (some β)) 0 P) :
    P ≤ (G*U).trace.re := by
  by_contra! n
  have a := (Complex.nonneg_iff.mp (trace_product g hu)).1
  have v : 2 ≤ (0:ℝ) := by
    apply lower_bound (sub_pos.mpr n) (M := (G*V).trace.re)
    intro t ht
    have e := test_bound hx hy tx ty hu hv tu tv l r k g h le_rfl zero_lt_one bound
      (exp_pos (-t)) (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) one_pos le_rfl 0
    have z : exp (-t)^2 = exp (-t*2) := by rw [pow_two,← exp_add,mul_two]
    rw [ite_eq_left rfl,ite_eq_left rfl,← exp_mul,Real.one_rpow,one_mul,z] at e
    rw [mul_zero,exp_zero,one_mul,sub_le_iff_le_add']
    have v := one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) p)
    exact ((le_mul_of_one_le_left (a.trans n.le) v).trans e).trans
      (add_le_add (mul_le_of_le_one_left a (sub_le_self _ (exp_pos _).le)) le_rfl)
  norm_num at v

end AngleExponent
