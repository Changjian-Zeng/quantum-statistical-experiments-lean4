import SpinLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace SpinGrouped
open Matrix BlockDiagMemory QuantumCommon GroupScales Real Filter Asymptotics
set_option maxHeartbeats 700000

variable {α L D κ ε β C p q c s : ℝ}

theorem eventually_ready (ha : 0 < α) (hl : 0 < L) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, endpoint α n < n ∧ 2 ≤ α*(n:ℝ)^((1:ℝ)/3) ∧
      D * log ((n:ℝ)+1) ≤ (endpoint α n:ℝ) ∧ exp (-(n:ℝ)*L) ≤ 1/2 := by
  have hp : (0:ℝ) < 1/3 := by norm_num
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_atTop hp).def
    (show 0 < α/(4*D) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log 2/L)),
    ht.eventually (eventually_ge_atTop (α+2)),ht.eventually (eventually_ge_atTop (2/α)),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hn' hx hy hz
  let x := (n:ℝ)^((1:ℝ)/3)
  have xp : 0 < x := by unfold x; linarith
  have cube : x^3 = (n:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have high : α < x^2 := by nlinarith [show α+2 ≤ x from hx]
  have top : α*x < (n:ℝ) := (mul_lt_mul_of_pos_right high xp).trans_eq
    (by rw [← cube]; ring)
  have low : 2 ≤ α*x := (div_le_iff₀' ha).mp hy
  refine ⟨(Nat.floor_lt (by positivity : 0 ≤ α*x)).mpr top,low,?_,?_⟩
  · have hh : log ((n:ℝ)+1) ≤ 2*log (n:ℝ) := by
      have s := log_le_log (by positivity : 0 < (n:ℝ)+1)
        (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
      simpa only [log_pow,Nat.cast_ofNat] using s
    change ‖log (n:ℝ)‖ ≤ α/(4*D)*‖x‖ at hz
    rw [norm_eq_abs,norm_eq_abs,abs_of_pos xp,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at hz
    have h₀ : α*x < (endpoint α n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hz,low,h₀,mul_le_mul_of_nonneg_left hh hd.le,
      mul_le_mul_of_nonneg_left (le_abs_self (log (n:ℝ))) hd.le]
  · rw [← exp_log (by norm_num : (0:ℝ) < 1/2),exp_le_exp,log_div (by simp) (by norm_num),log_one]
    linarith [(div_le_iff₀ hl).mp hn']

def LocalSelection (p q c s κ ε β C α L : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
    scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
    ((n-m:ℕ):ℝ) ≤ α * (n:ℝ)^((1:ℝ)/3) → Selection p q c s κ ε β C L n m

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}

theorem eventual_window (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ r, spinPairExact X Y p q c s r)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2) (hu : c^2+s^2=1)
    (ha : 0 < α) (hκ : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C) (hl : 0 < L)
    (sel : LocalSelection p q c s κ ε β C α L) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
      ∃ K : ℕ, (K:ℝ) ≤ ((8+64/(κ^2*ε))*(1+(2/α)^3))*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
        spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*L)) := by
  filter_upwards [sel,eventually_ready ha hl (scale_start_pos κ ε β C 6 0)] with n hn h
  obtain ⟨lo,l,hi,r⟩ := h
  intro m hmn hd
  apply window hx hy basis hp hp' hq hq' hu ha hκ he hb hC hmn lo l hd hi r
  apply hn _ (by omega)
  · rw [show n-max m (n-endpoint α n) = min (n-m) (endpoint α n) by omega,Nat.cast_min]
    exact le_min hd hi
  · exact (Nat.cast_le.mpr (show n-max m (n-endpoint α n) ≤ endpoint α n by omega)).trans
      (Nat.floor_le (by positivity))

theorem eventual_fixed (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ r, spinPairExact X Y p q c s r)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2) (hu : c^2+s^2=1)
    (ha : 0 < α) (hκ : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C) (hl : 0 < L)
    (sel : LocalSelection p q c s κ ε β C α L) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n-endpoint α n →
      spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*L)) := by
  let T := (8+64/(κ^2*ε))*(1+(2/α)^3)
  refine ⟨⌈T * (1+(2/α)^3)⌉₊,?_⟩
  filter_upwards [eventual_window hx hy basis hp hp' hq hq' hu ha hκ he hb hC hl sel,
    eventually_ready ha hl (scale_start_pos κ ε β C 6 0)] with n h g
  obtain ⟨lo,l,hi,_⟩ := g
  rw [← Nat.sub_sub_self lo.le] at hi
  obtain ⟨j,hj,chan⟩ := h _ (Nat.sub_le n (endpoint α n)) hi
  rw [Nat.sub_sub_self lo.le] at hj
  have cap : j ≤ ⌈T * (1+(2/α)^3)⌉₊ := Nat.cast_le.mp
    ((hj.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (endpoint_estimate ha l))
      (by positivity))).trans (Nat.le_ceil _))
  intro m hm
  obtain ⟨Φ,rk,x,y⟩ := shorten hm chan
  exact ⟨Φ,fun i => (rk i).trans cap,x,y⟩

end SpinGrouped
