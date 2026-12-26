import QuantumCommon.WindowLossBound
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real Filter Asymptotics
open scoped ComplexOrder MatrixOrder

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    {hx : IsQuantumState X} {hy : IsQuantumState Y}

theorem window_loss_fixed (h : arcBound X Y hx hy) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ {m j : ℕ}, m ≤ n → j ≤ k →
      ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
      spinOriginal X Y hx hy n m j ε → (n:ℝ) ≤ A*((n:ℝ)-m)^3 := by
  obtain ⟨C,hC,hb⟩ := window_loss_finite h
  let K := ((max 1 k : ℕ):ℝ)/C
  have hk : 0 < max 1 k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨8*K,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (√(K^5))),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*K))] with n hn hn'
  intro m j hmn hj ε he hs
  have hs' : spinOriginal X Y hx hy n m (max 1 k) ε := by
    obtain ⟨T,hT,h₁,h₂⟩ := hs
    exact ⟨T,fun i => (hT i).trans (hj.trans (le_max_right _ _)),h₁,h₂⟩
  exact (hb hmn (le_max_left _ _) ε he hs').2.2 (Real.sqrt_le_iff.mp hn).2 hn'

theorem window_loss_small {d : ℕ → ℝ}
    (hd : d =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/3))) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A*(d n)^3 < (n:ℝ) := by
  have h₀ := (hd.pow (show 0 < 3 by decide)).def
    (show 0 < 1/(2*A) by positivity)
  filter_upwards [h₀,eventually_gt_atTop (0:ℕ)] with n h hn
  have he : ((n:ℝ)^((1:ℝ)/3))^3 = (n:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h
  have hl := (le_abs_self _).trans h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  linarith only [hl,(show 0 < (n:ℝ) by positivity)]

theorem window_loss_no_small (h : arcBound X Y hx hy)
    (k : ℕ) (m : ℕ → ℕ)
    (hd : (fun n : ℕ => (n:ℝ)-m n) =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/3))) :
    ∀ᶠ n : ℕ in atTop, m n ≤ n → ∀ {j : ℕ}, j ≤ k →
      ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
      ¬ spinOriginal X Y hx hy n (m n) j ε := by
  obtain ⟨A,hA,hbound⟩ := window_loss_fixed h k
  filter_upwards [hbound,window_loss_small hd hA] with n hn hs
  exact fun hm _ hj ε he hc => hs.not_ge (hn hm hj ε he hc)

end QuantumCommon
