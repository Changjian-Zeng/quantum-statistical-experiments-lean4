import QuantumCommon.BlockMass
import QuantumCommon.RepeatSlope
import QuantumCommon.SharpTarget

/-! A uniform positive lower bound on common input mass, up to a fixed
factor, controls exact conversion and exponentially accurate first rows. -/
noncomputable section
namespace QuantumCommon
open Filter QCert Matrix
open scoped ComplexOrder

def traceSlope (p q : ℝ) := Real.log p / Real.log q

structure MassLaw (p q b : ℝ) : Prop where
  pin : 0 < p
  psmall : p < 1
  qout : 0 < q
  qsmall : q < 1
  factor : 1 ≤ b
  source : ∀ n : ℕ, CommonMass n (p^n / b)
  target : rightC.trace.re ≤ q

variable {p q b : ℝ}

theorem slope_pos (h : MassLaw p q b) : 0 < traceSlope p q :=
  div_pos_of_neg_of_neg (Real.log_neg h.pin h.psmall) (Real.log_neg h.qout h.qsmall)

theorem slope_lt_inv (h : MassLaw p q b) {a : ℕ} (ha : 0 < a) (hc : q < p^a) :
    traceSlope p q < 1 / (a:ℝ) := by
  have hl := Real.log_lt_log h.qout hc
  rw [Real.log_pow] at hl
  apply (div_lt_iff_of_neg (Real.log_neg h.qout h.qsmall)).mpr
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_lt_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).mpr (by rwa [mul_comm (Real.log p)])

theorem mass_exact_affine (h : MassLaw p q b) (n m : ℕ) (hf : exactOK n m) :
    (m:ℝ) ≤ traceSlope p q * n + Real.log b / (-Real.log q) := by
  have hb := zero_lt_one.trans_le h.factor
  apply slope_from_prefactor h.pin h.qout h.qsmall hb
  rw [mul_comm b]
  exact (div_le_iff₀ hb).mp ((exact_common_mass (h.source n) hf).trans
    (pow_le_pow_left₀ (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 h.target m))

theorem mass_exact_linear (h : MassLaw p q b) {n m : ℕ}
    (hf : plainBlocks gapSource gapTarget n m) : (m:ℝ) ≤ traceSlope p q * n :=
  remove_constant gap_stable
    (fun n m hx => mass_exact_affine h n m ((exactOK_iff_positive n m).mpr (exact_positive hx))) hf

theorem mass_rate (h : MassLaw p q b) :
    sSup (blockSlopes (plainBlocks gapSource gapTarget)) ≤ traceSlope p q := by
  apply (block_sup_lub gap_stable ⟨massSlope, gap_upper⟩).2
  rintro _ ⟨n,m,hn,hm,rfl⟩
  exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (mass_exact_linear h hm)

theorem mass_approx_prefix (h : MassLaw p q b) {n m k : ℕ} {δ : ℝ} (hf : approxOK δ n m)
    (hk : k ≤ m) (hd : δ ≤ rare^k) :
    (k:ℝ) ≤ traceSlope p q * n + Real.log (2*b) / (-Real.log q) := by
  have hb := zero_lt_one.trans_le h.factor
  apply slope_from_prefactor h.pin h.qout h.qsmall (mul_pos (by norm_num) hb)
  have hu := (prefix_common_mass (h.source n) hk hd hf).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 h.target k) (by norm_num))
  rw [mul_right_comm]
  exact (div_le_iff₀ hb).mp hu

theorem mass_approx_rate (h : MassLaw p q b) {lam : ℝ}
    (hl : traceSlope p q * decay < lam) :
    limsup (QRate.best (imperfect (fun n => Real.exp (-lam*n)))) atTop ≤ traceSlope p q := by
  have hc : 0 ≤ Real.log (2*b) / (-Real.log q) :=
    div_nonneg (Real.log_nonneg (by linarith [h.factor])) (neg_nonneg.mpr (Real.log_neg h.qout h.qsmall).le)
  apply schedule_upper (δ := fun n => Real.exp (-lam*n)) (slope_pos h).le _
    ((eventual_exp_prefix_iff (slope_pos h).le hc).mpr hl)
  intro n m hm k hk hd
  exact mass_approx_prefix h (imperfectKraus_approxOK ((imperfect_iff_kraus _ _ _).mp hm)) hk hd

/-- An explicit integer obstruction also rules out equality at the rational
slope. The first-row perturbation has the original exponential tolerance. -/
def StrictGap (a : ℕ) : Prop :=
  (∀ n m : ℕ, 0 < n → plainBlocks gapSource gapTarget n m → a*m < n) ∧
  sSup (blockSlopes (plainBlocks gapSource gapTarget)) < 1 / (a:ℝ) ∧
  sSup (eventualRates (plainBlocks gapSource gapTarget)) < 1 / (a:ℝ) ∧
  limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop < 1 / (a:ℝ) ∧
  (∀ lam : ℝ, decay / a ≤ lam →
    limsup (QRate.best (imperfect (fun n => Real.exp (-lam*n)))) atTop < 1 / (a:ℝ))

theorem strict_gap_of_power (h : MassLaw p q b) {a : ℕ} (ha : 0 < a) (hc : q < p^a) :
    StrictGap a := by
  have hu := slope_lt_inv h ha hc
  have hr := (mass_rate h).trans_lt hu
  have hp : perfect leftR leftS rightR rightS = plainBlocks gapSource gapTarget := by
    funext n m
    exact propext (perfect_iff_plain _ _ _ _ n m)
  refine ⟨?_,hr,by rw [gap_rate_forms.1]; exact hr,?_,?_⟩
  · intro n m hn hf
    have hm := (mass_exact_linear h hf).trans_lt (mul_lt_mul_of_pos_right hu
      (by exact_mod_cast hn : (0:ℝ) < n))
    rw [div_mul_eq_mul_div,one_mul] at hm
    have hi := (lt_div_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).mp hm
    rw [mul_comm] at hi
    exact_mod_cast hi
  · rw [hp,gap_best_tendsto.limsup_eq]
    exact hr
  · intro lam hlam
    have he := mul_lt_mul_of_pos_right hu decay_pos
    rw [div_mul_eq_mul_div,one_mul] at he
    exact (mass_approx_rate h (he.trans_le hlam)).trans_lt hu

end QuantumCommon
