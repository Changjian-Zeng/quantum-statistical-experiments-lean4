import Exponents
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.LiminfLimsup

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace QRate
open Filter Real

def excess (e L : ℝ) (k : ℕ) : ℝ := 2 * e * exp (k*L)

/-- For every allowed conversion and every retained output length,
    E is the cost after discarding, V the cost of the correction state.
    They satisfy data processing, an independent cost cap and convexity.
    This interface does not assume an asymptotic rate bound. -/
def Pays (ok : ℕ → ℕ → Prop) (X Y L : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ n m, ok n m → ∀ k ≤ m, ∃ E V : ℝ,
    E ≤ n*X ∧ V ≤ k*L ∧
    (1 + excess (err n) L k)*(k*Y) ≤ E + excess (err n) L k * V

def decays (lam : ℝ) (n : ℕ) := exp (-lam*n)

def rates (ok : ℕ → ℕ → Prop) (n : ℕ) : Set ℝ :=
  insert 0 {r | ∃ m : ℕ, ok n m ∧ r = (m:ℝ) / n}

def best (ok : ℕ → ℕ → Prop) (n : ℕ) : ℝ := sSup (rates ok n)

variable {ok : ℕ → ℕ → Prop} {X Y L lam : ℝ}

theorem exact_rate (hY : 0 < Y) (pay : Pays ok X Y L (fun _ => 0))
    {n m : ℕ} (hn : 0 < n) (hm : ok n m) : (m:ℝ) / n ≤ X / Y := by
  obtain ⟨E,V,hE,_,h⟩ := pay n m hm m le_rfl
  simp only [excess,mul_zero,zero_mul,add_zero,one_mul] at h
  rw [div_le_div_iff₀ (by exact_mod_cast hn) hY]
  linarith only [h,hE]

/-- Even when m is arbitrarily large, a truncated k ≤ n*t costs
    only a constant extra amount. No limit interchange is needed. -/
theorem correction {t : ℝ} (ht : 0 < t) (hL : 0 < L) (hgap : t*L < lam)
    {n k : ℕ} (hk : (k:ℝ) ≤ n*t) :
    excess (decays lam n) L k * (k*L) ≤ (2*t*L)/(lam-t*L) := by
  have hg : 0 < lam-t*L := sub_pos.mpr hgap
  have he : (n:ℝ)*(lam-t*L) ≤ exp (lam*n-k*L) := by
    linarith only [add_one_le_exp (lam*n-k*L),mul_le_mul_of_nonneg_right hk hL.le]
  have hid : excess (decays lam n) L k * (k*L) =
      (2*k*L) / exp (lam*n-k*L) := by
    unfold excess decays
    rw [mul_assoc 2, ← exp_add, show -lam*(n:ℝ)+k*L = -(lam*n-k*L) by ring,
      exp_neg,div_eq_mul_inv]
    ring
  rw [hid,div_le_div_iff₀ (exp_pos _) hg]
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*L*(lam-t*L) by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ 2*t*L by positivity)]

theorem exponential_eventual (hX : 0 ≤ X) (hY : 0 < Y) (hL : 0 < L)
    (hgap : X / Y * L < lam) (pay : Pays ok X Y L (decays lam))
    {s : ℝ} (hs : X/Y < s) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ok n m → (m:ℝ)/n ≤ s := by
  obtain ⟨t,hct,ht⟩ := exists_between (lt_min hs ((lt_div_iff₀ hL).mpr hgap))
  obtain ⟨hts,htl⟩ := lt_min_iff.mp ht
  have ht0 := (div_nonneg hX hY.le).trans_lt hct
  have hg := (lt_div_iff₀ hL).mp htl
  have hty : 0 < t*Y-X := sub_pos.mpr ((div_lt_iff₀ hY).mp hct)
  obtain ⟨N,hN⟩ := exists_nat_gt ((Y+(2*t*L)/(lam-t*L))/(t*Y-X))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfar := (div_lt_iff₀ hty).mp (hN.trans_le (Nat.cast_le.mpr hn))
  intro m hm
  by_contra! hm'
  let k := ⌊(n:ℝ)*t⌋₊
  have hk : (k:ℝ) ≤ n*t := Nat.floor_le (by positivity)
  have hk' : (n:ℝ)*t < k+1 := Nat.lt_floor_add_one _
  have hkm : k ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hk.trans (by linarith only [mul_lt_mul_of_pos_left hts hn0,(lt_div_iff₀ hn0).mp hm'])
  obtain ⟨E,V,hE,hV,hcost⟩ := pay n m hm k hkm
  have hd : 0 ≤ excess (decays lam n) L k := by unfold excess decays; positivity
  have hv := (mul_le_mul_of_nonneg_left hV hd).trans (correction ht0 hL hg hk)
  have hpos : 0 ≤ excess (decays lam n) L k * (k*Y) := by positivity
  linarith only [hfar,hE,hcost,hv,hpos,mul_lt_mul_of_pos_right hk' hY]

theorem best_limsup (hX : 0 ≤ X) (hY : 0 < Y)
    (h : ∀ s : ℝ, X/Y < s → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ok n m → (m:ℝ)/n ≤ s) :
    limsup (best ok) atTop ≤ X/Y := by
  by_contra! bad
  obtain ⟨s,hs,hsmall⟩ := exists_between bad
  have hev : ∀ᶠ n : ℕ in atTop, 0 ≤ best ok n ∧ best ok n ≤ s := by
    filter_upwards [h s hs] with n hn
    have h0 : (0:ℝ) ∈ rates ok n := Set.mem_insert _ _
    have hbound : ∀ x ∈ rates ok n, x ≤ s := by
      rintro x (rfl|⟨m,hm,rfl⟩)
      · exact (div_nonneg hX hY.le).trans hs.le
      · exact hn m hm
    exact ⟨le_csSup ⟨s,hbound⟩ h0, csSup_le ⟨0,h0⟩ hbound⟩
  exact (not_lt.mpr (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun _ a => a.1))
    (hev.mono fun _ a => a.2))) hsmall

theorem exact_limsup (hX : 0 ≤ X) (hY : 0 < Y) (pay : Pays ok X Y L (fun _ => 0)) :
    limsup (best ok) atTop ≤ X/Y := by
  apply best_limsup hX hY
  intro s hs
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact fun _ hm => (exact_rate hY pay (by omega) hm).trans hs.le

theorem exponential_limsup (hX : 0 ≤ X) (hY : 0 < Y) (hL : 0 < L)
    (hgap : X / Y * L < lam) (pay : Pays ok X Y L (decays lam)) :
    limsup (best ok) atTop ≤ X/Y :=
  best_limsup hX hY fun _ hs => exponential_eventual hX hY hL hgap pay hs


/-- Obtain the entropy interface from states in a real vector space
    with a cone P and mass functional tr. R is the ideal output, U
    the identity, F the entropy at the exact reference state. -/
theorem pays_of_states {S : ℕ → Type} [∀ k, AddCommGroup (S k)] [∀ k, Module ℝ (S k)]
    (P : ∀ k, S k → Prop) (tr : ∀ k, S k →ₗ[ℝ] ℝ)
    (F : ∀ k, S k → ℝ) (R U : ∀ k, S k)
    (padd : ∀ k v w, P k v → P k w → P k (v+w))
    (pscale : ∀ k (a : ℝ) v, 0 ≤ a → P k v → P k (a • v))
    (mass : ∀ k, tr k (R k) = 1)
    (spec : ∀ k, P k (exp (k*L) • R k - U k))
    (tensor : ∀ k, F k (R k) = k*Y)
    (cap : ∀ k v, P k v → tr k v = 1 → F k v ≤ k*L)
    (conv : ∀ k v w, P k v → tr k v = 1 → P k w → tr k w = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      F k (a • v + b • w) ≤ a * F k v + b * F k w)
    (outputs : ∀ n m, ok n m → ∀ k ≤ m, ∃ W : S k,
      P k W ∧ tr k W = 1 ∧ F k W ≤ n*X ∧ P k (R k + (2*decays lam n) • U k - W)) :
    Pays ok X Y L (decays lam) := by
  intro n m h k hk
  obtain ⟨W,hw,hw1,hfw,hdist⟩ := outputs n m h k hk
  let d := excess (decays lam n) L k
  have hd : 0 < d := by unfold d excess decays; positivity
  have hd1 : 0 < 1+d := by positivity
  let V := d⁻¹ • ((1+d) • R k - W)
  have hpos : P k ((1+d) • R k - W) := by
    have ht := pscale k (2*decays lam n) _ (by unfold decays; positivity) (spec k)
    have hs := padd k _ _ hdist ht
    rw [smul_sub,smul_smul] at hs
    rw [add_smul,one_smul]
    change P k (R k + (2*decays lam n*exp (k*L)) • R k - W)
    rwa [show R k + (2*decays lam n) • U k - W +
        ((2*decays lam n*exp (k*L)) • R k - (2*decays lam n) • U k) =
        R k + (2*decays lam n*exp (k*L)) • R k - W by abel] at hs
  have hv : P k V := pscale k _ _ (inv_pos.mpr hd).le hpos
  have hv1 : tr k V = 1 := by
    unfold V
    rw [map_smul,map_sub,map_smul,mass,hw1,smul_eq_mul,smul_eq_mul,
      mul_one,add_sub_cancel_left,inv_mul_cancel₀ hd.ne']
  refine ⟨F k W,F k V,hfw,cap k V hv hv1,?_⟩
  have he := conv k W V hw hw1 hv hv1 (1/(1+d)) (d/(1+d)) (by positivity)
    (by positivity) (by rw [← add_div, div_self hd1.ne'])
  have hid : (1/(1+d)) • W + (d/(1+d)) • V = R k := by
    unfold V
    rw [smul_smul,show d/(1+d)*d⁻¹ = 1/(1+d) by field_simp,← smul_add,
      add_sub_cancel,smul_smul,one_div,inv_mul_cancel₀ hd1.ne',one_smul]
  rw [hid,tensor,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at he
  change (1+d)*(k*Y) ≤ F k W+d*F k V
  linarith only [(le_div_iff₀ hd1).mp he]

/-- In the exact case the cost bound need only hold at full length. -/
theorem pays_of_exact (hY : 0 ≤ Y)
    (h : ∀ n m, ok n m → (m:ℝ)*Y ≤ n*X) :
    Pays ok X Y L (fun _ => 0) := by
  intro n m hm k hk
  refine ⟨(m:ℝ)*Y,k*L,h n m hm,le_rfl,?_⟩
  simp only [excess,mul_zero,zero_mul,add_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hY

end QRate
#print axioms QRate.excess
#print axioms QRate.Pays
#print axioms QRate.decays
#print axioms QRate.rates
#print axioms QRate.best
#print axioms QRate.exact_rate
#print axioms QRate.correction
#print axioms QRate.exponential_eventual
#print axioms QRate.best_limsup
#print axioms QRate.exact_limsup
#print axioms QRate.exponential_limsup
#print axioms QRate.pays_of_states
#print axioms QRate.pays_of_exact
