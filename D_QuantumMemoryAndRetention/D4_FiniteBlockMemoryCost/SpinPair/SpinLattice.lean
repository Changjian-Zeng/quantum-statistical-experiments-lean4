import SpinCritical
import QuantumCommon.WindowInverse

noncomputable section
namespace SpinLattice
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped Filter
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1900000

theorem fifth {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)^((1:ℝ)/5) ∧
      D*log ((n:ℝ)+1) ≤ (n:ℝ)^((1:ℝ)/5) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).def
    (show 0 < 1/(2*D) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hz
  let x := (n:ℝ)^((1:ℝ)/5)
  have hx : 1 ≤ x := one_le_rpow (by linarith) (by norm_num)
  have hh : log ((n:ℝ)+1) ≤ 2*log (n:ℝ) := by
    have s := log_le_log (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using s
  change ‖log (n:ℝ)‖ ≤ 1/(2*D)*‖x‖ at hz
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hx),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hz
  exact ⟨hx,show D*log ((n:ℝ)+1) ≤ x by
    linarith only [hz,mul_le_mul_of_nonneg_left hh hD.le,
      mul_le_mul_of_nonneg_left (le_abs_self (log (n:ℝ))) hD.le]⟩

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}
variable (hx : IsQuantumState X) (hy : IsQuantumState Y)
  (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X)
include hx hy hX hY hne

theorem matching :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      (n:ℝ)^((1:ℝ)/5) ≤ ((n-m:ℕ):ℝ) →
      let d := ((n-m:ℕ):ℝ)
      A*(1+n/d^3) ≤ (windowOptimum X Y n m:ℝ) ∧
      (windowOptimum X Y n m:ℝ) ≤ C*(1+n/d^3) := by
  obtain ⟨D,C,hD,hC,f⟩ := critical_upper hx hy hX hY hne
  obtain ⟨A,hA,g⟩ := window_optimal_scales hx hy hX hY hne
  refine ⟨A,C,hA,hC,?_⟩
  filter_upwards [f,fifth (zero_lt_one.trans_le hD)] with n h hn
  intro m hm hd
  let d := ((n-m:ℕ):ℝ)
  have step : (m:ℝ)+d=n := by unfold d; rw [Nat.cast_sub hm]; ring
  have t : (n:ℝ) ≤ (1+d)^5 := by
    have k : ((n:ℝ)^((1:ℝ)/5))^5 = n := by
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
    exact k.ge.trans (pow_le_pow_left₀ (by positivity) (hd.trans
      (le_add_of_nonneg_left zero_le_one)) _)
  obtain ⟨K,hK,y⟩ := h m hm (hn.2.trans hd)
  exact ⟨(g n m d hm step).2 t (hn.1.trans hd),
    (Nat.cast_le.mpr ((window_min_iff hx hy hm).mpr y)).trans hK⟩

theorem bounded {α : ℝ} (ha : 0 < α) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n-endpoint α n →
      spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*arcRadius X Y)) := by
  obtain ⟨D,C,hD,hC,f⟩ := critical_upper hx hy hX hY hne
  have hr := (arc_quantum_unique X Y hx hy hX hY hne).1
  let K := ⌈C*(1+(2/α)^3)⌉₊
  have hK : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [f,eventually_ready ha hr (zero_lt_one.trans_le hD)] with n h g
  obtain ⟨lo,l,hi,_⟩ := g
  rw [← Nat.sub_sub_self lo.le] at hi
  obtain ⟨j,hj,chan⟩ := h _ (Nat.sub_le n (endpoint α n)) hi
  rw [Nat.sub_sub_self lo.le] at hj
  have cap : j ≤ K := Nat.cast_le.mp
    ((hj.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (endpoint_estimate ha l))
      hC.le)).trans (Nat.le_ceil _))
  intro m hm
  obtain ⟨Φ,rk,x,y⟩ := shorten hm chan
  exact ⟨Φ,fun i => (rk i).trans cap,x,y⟩

theorem fixed_dimension {α : ℝ} (ha : 0 < α) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
        (n:ℝ) ≤ A*(windowDrop X Y n k:ℝ)^3 ∧
        (windowDrop X Y n k:ℝ) ≤ α*(n:ℝ)^((1:ℝ)/3) := by
  obtain ⟨K,hK,u⟩ := bounded hx hy hX hY hne ha
  refine ⟨K,hK,?_⟩
  intro k hk
  have h := hK.trans hk
  obtain ⟨A,hA,l⟩ := window_drop_lower hx hy hX hY hne h
  refine ⟨A,hA,?_⟩
  filter_upwards [l,u] with n hn h₁
  have d := (window_min_iff hx hy (Nat.sub_le n (endpoint α n))).mpr (h₁ _ le_rfl)
  have j := (window_drop_iff hx hy h).mpr (d.trans hk)
  exact ⟨hn,(Nat.cast_le.mpr j).trans (Nat.floor_le (by positivity))⟩

end SpinLattice
