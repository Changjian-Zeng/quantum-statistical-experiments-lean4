import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace QRate
open Real

def specTrace (h : ℝ) := 2 + (1 - 2*h^2)^2 / (h*(1-h^2))
def target (L : ℝ) := (L-1)/(L+1) * log L
def noise (h : ℝ) := 2 * log (1/h)
def source (h Z : ℝ) :=
  (1-h)*Z + h*(1-2*h^2)*log ((1-h^2)/h^2)

theorem target_formula {L p : ℝ} (hl : 1 < L) (hw : p*L+(1-p)*(1/L)=1) :
    p = 1/(L+1) ∧ p*(L*log L)+(1-p)*(1/L*log (1/L)) = target L := by
  have h0 : 0 < L := zero_lt_one.trans hl
  have h1 : 0 < L-1 := sub_pos.mpr hl
  have hp : p = 1/(L+1) := by
    apply (eq_div_iff (by positivity : L+1 ≠ 0)).mpr
    apply mul_right_cancel₀ h1.ne'
    field_simp at hw
    linarith only [hw]
  refine ⟨hp,?_⟩
  unfold target
  rw [hp,one_div L,log_inv]
  field_simp
  ring

variable {h L Z : ℝ}

theorem large_root (hh : 0 < h) (hu : h ≤ 1/4) :
    ∃ L : ℝ, 1 ≤ L ∧ L + 1/L = specTrace h := by
  let a := specTrace h
  have hb : h^2 < 1 := by nlinarith
  have ha : 2 ≤ a := le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
    (mul_nonneg hh.le (sub_nonneg.mpr hb.le)))
  let y := Real.sqrt (a^2-4)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hsq : y^2 = a^2-4 := Real.sq_sqrt (by nlinarith only [ha])
  let z := (a+y)/2
  have hz : 1 ≤ z := by unfold z; linarith
  have hp : 0 < z := by linarith
  refine ⟨z,hz,?_⟩
  change z + 1/z = a
  rw [← eq_sub_iff_add_eq',div_eq_iff hp.ne']
  unfold z
  nlinarith only [hsq]

theorem root_bound (hh : 0 < h) (hu : h ≤ 1/4)
    (hL : 1 ≤ L) (he : L + 1/L = specTrace h) : 1/h ≤ L := by
  have hb : 0 < 1 - h^2 := by nlinarith
  have h1 : 1 - h ≤ (1 - 2*h^2)^2 := by
    nlinarith only [sq_nonneg (h^2),mul_nonneg hh.le (sub_nonneg.mpr hu)]
  have hr : (1-h)/h ≤ (1 - 2*h^2)^2 / (h*(1-h^2)) := by
    rw [div_le_div_iff₀ hh (mul_pos hh hb)]
    calc
      _ ≤ (1-h)*h := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hu])
        exact mul_le_of_le_one_right hh.le (sub_le_self _ (sq_nonneg h))
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hh.le
  rw [sub_div,div_self hh.ne'] at hr
  have hi : 1/L ≤ 1 := by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hL
  unfold specTrace at he
  linarith only [hi,he,hr]

theorem log_floor (hh : 0 < h) (hu : h ≤ 1/4) : 3/4 ≤ log (1/h) := by
  rw [one_div,log_inv]
  linarith only [hu,log_le_sub_one_of_pos hh]

theorem entropy_floor (hh : 0 < h) (hu : h ≤ 1/4)
    (hL : 1 ≤ L) (he : L + 1/L = specTrace h) :
    log (1/h) / 2 ≤ target L := by
  have hr := root_bound hh hu hL he
  have h4 : 4 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith only [hu])
  have ha : 1/2 ≤ (L-1)/(L+1) :=
    (le_div_iff₀ (by linarith only [hL])).mpr (by linarith only [hr,h4])
  have hb := log_le_log (one_div_pos.mpr hh) hr
  have hc : 0 ≤ log (1/h) := by linarith only [log_floor hh hu]
  unfold target
  rw [div_eq_inv_mul]
  exact mul_le_mul (by simpa only [one_div] using ha) hb hc (by
    exact le_trans (by norm_num) ha)

theorem source_cap (hh : 0 < h) (hu : h ≤ 1/4)
    (hz : Z ≤ log ((1+h)/(1-h))) : source h Z ≤ 6*h*log (1/h) := by
  have hd : 0 < 1 - h := by linarith
  have hb : 0 < 1 - h^2 := by nlinarith
  have hq : (1+h)/(1-h) ≤ 1 + 3*h := by
    rw [div_le_iff₀ hd]
    nlinarith
  have hz' : Z ≤ 3*h := by
    exact hz.trans ((log_le_sub_one_of_pos (div_pos (by linarith only [hh] : 0 < 1+h) hd)).trans (by linarith only [hq]))
  have hs : log ((1-h^2)/h^2) ≤ 2*log (1/h) := by
    rw [log_div hb.ne' (pow_ne_zero _ hh.ne'),log_pow,one_div,log_inv]
    norm_num
    linarith only [log_le_sub_one_of_pos hb,sq_nonneg h]
  have hcoef : 0 ≤ 1-2*h^2 := by nlinarith
  have hl : 0 ≤ log (1/h) := by linarith only [log_floor hh hu]
  have hx : (1-h)*Z ≤ 3*h := (mul_le_mul_of_nonneg_left hz' hd.le).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hh.le))
  have ht : h*(1-2*h^2)*log ((1-h^2)/h^2) ≤ h*(2*log (1/h)) := by
    exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hh.le hcoef)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh.le
        (sub_le_self _ (by positivity))) (by positivity))
  unfold source
  linarith only [hx,ht,mul_le_mul_of_nonneg_left (log_floor hh hu) hh.le]

theorem ratio_cap (hh : 0 < h) (hu : h ≤ 1/4)
    (hL : 1 ≤ L) (he : L + 1/L = specTrace h)
    (hz : Z ≤ log ((1+h)/(1-h))) :
    0 < target L ∧ source h Z / target L ≤ 12*h := by
  have hf := entropy_floor hh hu hL he
  have hp : 0 < target L := by linarith only [hf,log_floor hh hu]
  refine ⟨hp,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [source_cap hh hu hz,mul_le_mul_of_nonneg_left hf hh.le]

theorem choose_scale {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    ∃ h : ℝ, 0 < h ∧ h < 1/4 ∧ 12*h < eta ∧ 12*h*noise h < lam := by
  obtain ⟨t,ht,ht'⟩ := exists_between
    (show (0:ℝ) < min (1/4) (min (eta/12) (lam/48)) by positivity)
  have ht1 := (lt_min_iff.mp ht').1
  obtain ⟨he,hl⟩ := lt_min_iff.mp (lt_min_iff.mp ht').2
  refine ⟨t^2,by positivity,by nlinarith,by nlinarith,?_⟩
  have hlog : log (1/(t^2)) ≤ 2*(1/t) := by
    simp only [one_div,← inv_pow,log_pow,Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (inv_pos.mpr ht)]
  have hc : t^2 * (2*(1/t)) = 2*t := by field_simp
  unfold noise
  linarith only [hl,hc,mul_le_mul_of_nonneg_left hlog (sq_nonneg t)]

end QRate
#print axioms QRate.specTrace
#print axioms QRate.target
#print axioms QRate.noise
#print axioms QRate.source
#print axioms QRate.target_formula
#print axioms QRate.large_root
#print axioms QRate.root_bound
#print axioms QRate.log_floor
#print axioms QRate.entropy_floor
#print axioms QRate.source_cap
#print axioms QRate.ratio_cap
#print axioms QRate.choose_scale
