import SlopeWeights

noncomputable section
namespace FlagSlopes
open Real Matrix QuantumFlags
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

namespace Labels

variable (p : Labels X Y U V) {Z : Matrix I I ℂ} {W : Matrix O O ℂ}
  {s t : ℝ} {a : p.J → ℝ}

theorem transport (act : ∀ k, ∑ j, a j • (∑ r, p.K j k r * Z * (p.K j k r)ᴴ) = a k • W)
    (pos : ∀ j, 0 < a j)
    (ratio : ∀ j k, exp (t*(p.coordinate k - p.coordinate j)) * p.weight s j =
      p.weight s k/a k * a j) :
    (p.instrument s).shifted Z t = W := by
  change (∑ z : p.J × p.J × p.R, exp (t*p.move z) • (p.instrument s).branch Z z) = W
  simp only [Fintype.sum_prod_type,p.branch,move,smul_smul,ratio]
  rw [Finset.sum_comm]
  have f (k : p.J) : ∑ j, ∑ r, (p.weight s k/a k * a j) •
      (p.K j k r * Z * (p.K j k r)ᴴ) = p.weight s k • W := by
    simp only [mul_smul,← Finset.smul_sum,act]
    rw [smul_smul,div_mul_cancel₀ _ (pos k).ne']
  rw [show (∑ k, ∑ j, ∑ r, (p.weight s k/a k * a j) •
      (p.K j k r * Z * (p.K j k r)ᴴ)) = ∑ k, p.weight s k • W from
    Finset.sum_congr rfl (fun k _ => f k),← Finset.sum_smul,p.weight_sum,one_smul]

theorem balance (act : ∀ k, ∑ j, a j • (∑ r, p.K j k r * Z * (p.K j k r)ᴴ) = a k • W)
    (tz : Z.trace = 1) (tw : W.trace = 1) (eq : ∀ j, p.weight s j = a j) :
    ∑ z, (p.instrument s).move z * ((p.instrument s).branch Z z).trace.re = 0 := by
  let F := fun j k => a j * (∑ r, p.K j k r * Z * (p.K j k r)ᴴ).trace.re
  have source (j : p.J) : ∑ k, F j k = a j := by
    have g : (∑ k, ∑ r, (p.K j k r * Z * (p.K j k r)ᴴ).trace) = 1 := by
      simp_rw [Matrix.trace_mul_cycle (p.K j _ _) Z]
      simp only [← Matrix.trace_sum,← Matrix.sum_mul,p.tp j,one_mul,tz]
    simp only [F,← Finset.mul_sum,Matrix.trace_sum,← Complex.re_sum,g,Complex.one_re,mul_one]
  have target (k : p.J) : ∑ j, F j k = a k := by
    have h := congrArg (fun M => M.trace.re) (act k)
    simpa only [F,Matrix.trace_sum,Matrix.trace_smul,Complex.real_smul,Complex.re_sum,
      Complex.re_ofReal_mul,tw,Complex.one_re,mul_one,Complex.ofReal_re] using h
  change (∑ z : p.J × p.J × p.R, p.move z * ((p.instrument s).branch Z z).trace.re) = 0
  simp only [Fintype.sum_prod_type,p.branch,move,eq,Matrix.trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,← Finset.mul_sum,← Complex.re_sum,← Matrix.trace_sum]
  change (∑ j, ∑ k, (p.coordinate k - p.coordinate j)*F j k) = 0
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,source]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,target,sub_self]

include p in
theorem test (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (s : ℝ) : Test X Y U V s := by
  have i := p.transport p.left p.ha (p.left_transfer s)
  have j := p.transport p.right p.hb (p.right_transfer s)
  refine ⟨p.instrument s,i,j,Instrument.moment_zero _ tx (by rw [i,tu]) ?_,
    Instrument.moment_zero _ ty (by rw [j,tv]) ?_⟩
  · rintro rfl
    exact p.balance p.left tx tu p.left_weight
  intro h
  rw [sub_eq_zero.mp h]
  exact p.balance p.right ty tv p.right_weight

end Labels

theorem classical_test (h : HasClassicalReturn X Y U V)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    ∀ s, Test X Y U V s :=
  (labels_iff.mpr h).elim fun p => p.test tx ty tu tv

end FlagSlopes

