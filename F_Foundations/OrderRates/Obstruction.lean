import TargetPair
import Views
import Small
import Truncate
import Converse

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open Filter

def exactOK (n m : ℕ) : Prop :=
  ∃ T : Sq (IxPow (Bit ⊕ Bit) n) →ₗ[ℂ] Sq (IxPow Bit m),
    PTP T ∧ T (tpow leftR n) = tpow rightR m ∧ T (tpow leftS n) = tpow rightS m

def approxOK (δ : ℝ) (n m : ℕ) : Prop :=
  ∃ T : Sq (IxPow (Bit ⊕ Bit) n) →ₗ[ℂ] Sq (IxPow Bit m),
    PTP T ∧ T (tpow leftS n) = tpow rightS m ∧
    ∃ hw : (T (tpow leftR n)).IsHermitian,
      traceDist (T (tpow leftR n)) (tpow rightR m) hw (tpow_pd rightR_valid.1 m).1 ≤ δ

def decay : ℝ := -Real.log rare
def expOK (n m : ℕ) : Prop := approxOK (Real.exp (-decay*n)) n m

theorem decay_pos : 0 < decay :=
  neg_pos.mpr (Real.log_neg (by norm_num [rare,noise]) (by norm_num [rare,noise]))

theorem exp_rate (n : ℕ) : Real.exp (-decay*n) = rare^n := by
  rw [decay,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num [rare,noise])]

theorem mass_comp {k m n : ℕ} (hm : 0 < m) (hn : n ≤ k*m) {r : ℝ} (hr : 0 ≤ r)
    (hh : r < ((65025:ℝ)/65536)^k) : r^m < sharedM.trace.re^n := by
  rw [sharedM_trace]
  have u := pow_lt_pow_left₀ hh hr hm.ne'
  rw [← pow_mul] at u
  exact u.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)

theorem exact_finite {n m : ℕ} (hn : 0 < n) (h : exactOK n m) : 265*m < n := by
  obtain ⟨T,ht,hr,hs⟩ := h
  have w := common_tpow_trace ht hr hs rightR_valid.1 rightC_psd rightC_mean
    sharedM_psd leftR_ge leftS_ge
  by_contra! bad
  have c := mass_comp (m:=m) (by omega) bad (r:=1/8) (by norm_num) (by
    rw [show (265:ℕ) = 128+137 by decide, pow_add]
    norm_num)
  exact (not_lt_of_ge (w.trans (pow_le_pow_left₀
    (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 rightC_trace m))) c

theorem double_mass (k : ℕ) (hk : 0 < k) :
    2 * rightC.trace.re ^ k ≤ (1/4:ℝ)^k := by
  have p : 0 ≤ rightC.trace.re := (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1
  have e : (2:ℝ) ≤ 2^k := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have he := mul_le_mul e (pow_le_pow_left₀ p rightC_trace k) (pow_nonneg p k) (by positivity)
  rw [← mul_pow, show (2:ℝ)*(1/8) = 1/4 by norm_num] at he
  exact he

theorem approximate_finite {n m : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ : δ ≤ rare^(min n m)) (h : approxOK δ n m) : 128*m < n := by
  obtain ⟨T,ht,hs,hw,hd⟩ := h
  have e : (T (tpow leftR n)).trace = (tpow rightR m).trace := by
    rw [ht.2,tpow_trace,tpow_trace,leftR_valid.2,rightR_valid.2,one_pow,one_pow]
  obtain ⟨P,N,hp,hq,he,hh⟩ := dist_split hw (tpow_pd rightR_valid.1 m).1 e hd
  have w := common_truncated ht he hs rightR_valid.1 rightC_psd rightC_mean
    sharedM_psd leftR_ge leftS_ge rightR_valid.2 rightS_valid.2 hp hq hh
    (by norm_num [rare,noise] : 0 ≤ rare) right_floor (min_le_right n m) hδ
  by_contra! bad
  have hk : 0 < min n m := by omega
  have g := mass_comp hk (by omega : n ≤ 128*(min n m)) (r:=1/4) (by norm_num) (by norm_num)
  exact (not_lt_of_ge (w.trans (double_mass _ hk))) g

theorem exp_finite {n m : ℕ} (hn : 0 < n) (h : expOK n m) : 128*m < n := by
  apply approximate_finite hn _ h
  rw [exp_rate]
  exact pow_le_pow_of_le_one (by norm_num [rare,noise]) (by norm_num [rare,noise])
    (min_le_left n m)

theorem rate_lim {ok : ℕ → ℕ → Prop} {k : ℕ} (hk : 0 < k)
    (h : ∀ {n m : ℕ}, 0 < n → ok n m → k*m < n) :
    limsup (QRate.best ok) atTop ≤ 1/(k:ℝ) := by
  have p : (0:ℝ) < k := by exact_mod_cast hk
  apply QRate.best_limsup zero_le_one p
  intro s hs
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro m hm
  refine le_trans ?_ hs.le
  have e : (k:ℝ)*m < n := by exact_mod_cast h hn hm
  rw [div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n) p,one_mul,mul_comm]
  exact e.le

theorem exact_limit {ok : ℕ → ℕ → Prop} (hh : ∀ n m, ok n m → exactOK n m) :
    limsup (QRate.best ok) atTop ≤ 1/265 := by
  simpa using rate_lim (k:=265) (ok:=ok) (by decide)
    (fun hn hm => exact_finite hn (hh _ _ hm))

theorem exp_limit {ok : ℕ → ℕ → Prop} (hh : ∀ n m, ok n m → expOK n m) :
    limsup (QRate.best ok) atTop ≤ 1/128 := by
  simpa using rate_lim (k:=128) (ok:=ok) (by decide)
    (fun hn hm => exp_finite hn (hh _ _ hm))

end QCert

#print axioms QCert.exactOK
#print axioms QCert.approxOK
#print axioms QCert.decay
#print axioms QCert.expOK
#print axioms QCert.decay_pos
#print axioms QCert.exp_rate
#print axioms QCert.mass_comp
#print axioms QCert.exact_finite
#print axioms QCert.double_mass
#print axioms QCert.approximate_finite
#print axioms QCert.exp_finite
#print axioms QCert.rate_lim
#print axioms QCert.exact_limit
#print axioms QCert.exp_limit
