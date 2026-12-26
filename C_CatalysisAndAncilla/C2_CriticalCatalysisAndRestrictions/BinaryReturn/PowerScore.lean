import PowerPeak
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

def score (s a b : ℝ) :=
  if s = 0 then a else (a ^ (1-s) * b ^ s)/((1-s) ^ (1-s) * s ^ s)

theorem score_le {s a b : ℝ} (p : 0 ≤ s) (q : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ℝ) :
    score s a b ≤ exp (s*h)*a + exp ((s-1)*h)*b := by
  by_cases z : s = 0
  · subst s
    simpa [score] using le_add_of_nonneg_right (a := a) (mul_nonneg (exp_pos (-h)).le hb)
  have u := sub_pos.mpr q
  have v : 0 < s := p.lt_of_ne (Ne.symm z)
  have l := geom_mean_le_arith_mean2_weighted u.le p
    (mul_nonneg (exp_pos (s*h)).le (div_nonneg ha u.le))
    (mul_nonneg (exp_pos ((s-1)*h)).le (div_nonneg hb p)) (sub_add_cancel 1 s)
  rw [mul_left_comm (1-s),mul_div_cancel₀ _ u.ne',mul_left_comm s,mul_div_cancel₀ _ v.ne'] at l
  refine le_trans (le_of_eq ?_) l
  rw [score,ite_eq_right z,Real.mul_rpow (exp_pos _).le (div_nonneg ha u.le),
    Real.mul_rpow (exp_pos _).le (div_nonneg hb p),← Real.exp_mul,← Real.exp_mul,
    Real.div_rpow ha u.le,Real.div_rpow hb p,mul_mul_mul_comm,← exp_add,
    show s*h*(1-s)+(s-1)*h*s = 0 by ring,exp_zero,one_mul]
  ring

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [Fintype R]

def value (G : Matrix O O ℂ) (u : Bool → ℂ) (B : Matrix (Bool × O) (Bool × O) ℂ) :=
  (G * ((rayOut O u)ᴴ * B * rayOut O u)).trace.re

theorem value_pos {G : Matrix O O ℂ} {u : Bool → ℂ} {B : Matrix (Bool × O) (Bool × O) ℂ}
    (g : G.PosSemidef) (b : B.PosSemidef) : 0 ≤ value G u B := by
  have h := (b.conjTranspose_mul_mul_same (rayOut O u)).mul_mul_conjTranspose_same (CFC.sqrt G)
  have t := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rwa [Matrix.trace_mul_cycle,(CFC.sqrt_nonneg G).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self G g.nonneg] at t

theorem value_ray (G U : Matrix O O ℂ) {u : Bool → ℂ} (h : rayInner u u = 1) :
    value G u (ray u ⊗ₖ U) = (G * U).trace.re := by
  rw [value,← FlagAngles.expand,← Matrix.mul_assoc (rayOut O u)ᴴ,
    ← Matrix.mul_assoc (rayOut O u)ᴴ,rayOut_inner,h,one_smul,Matrix.one_mul,
    Matrix.mul_assoc U,rayOut_inner,h,one_smul,Matrix.mul_one]

def branch (X : Matrix I I ℂ) (u : Bool → ℂ) (K : Matrix (Bool × O) (I × Bool) ℂ) :=
  K * (X ⊗ₖ ray u) * Kᴴ

omit [DecidableEq I] in
theorem weighted {a : J → ℝ} {X : Matrix I I ℂ} {U : Matrix O O ℂ} {u : J → Bool → ℂ}
    {K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ} {d : J → J → R → ℝ} {s : ℝ}
    (f : Fit a (input X u) (output U u) K d s)
    (h : ∀ j, rayInner (u j) (u j) = 1) (w : J → ℝ) (G : Matrix O O ℂ) :
    (∑ j, a j * ∑ k, ∑ r, w k * (exp (s*d j k r) *
      value G (u k) (branch X (u j) (K j k r)))) = (∑ k, a k*w k) * (G*U).trace.re := by
  have e (k : J) : (∑ j, a j * ∑ r, exp (s*d j k r) *
      value G (u k) (branch X (u j) (K j k r))) = a k * (G*U).trace.re := by
    have b := congrArg (value G (u k)) (f.column k)
    have q := value_ray G U (h k)
    simp only [value] at q
    simpa only [branch,input,output,value,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
      Matrix.smul_mul,trace_sum,trace_smul,Complex.real_smul,Complex.re_sum,
      Complex.re_ofReal_mul,q] using b
  simp only [← Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (a k),mul_assoc,← e]
  simp only [Finset.mul_sum,mul_left_comm (w k)]

end FlagPowers
