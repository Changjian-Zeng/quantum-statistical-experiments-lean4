import QuantumCommon.WindowOptimum
import QuantumCommon.WindowThreshold
import QuantumCommon.WindowFeasible

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ} {n m k : ℕ}


theorem window_nonempty (hx : IsQuantumState X) (hy : IsQuantumState Y) (hm : m ≤ n) :
    (windowSet X Y n m).Nonempty :=
  ⟨m+1,(window_mem hx hy).mpr ⟨by omega,window_feasible X Y hx hy hm⟩⟩

theorem window_attained (hx : IsQuantumState X) (hy : IsQuantumState Y) (hm : m ≤ n) :
    1 ≤ windowOptimum X Y n m ∧ windowOptimum X Y n m ≤ m+1 ∧
    spinOriginal X Y hx hy n m (windowOptimum X Y n m)
      (fun _ => exp (-(n:ℝ)*arcRadius X Y)) := by
  have hf := window_nonempty hx hy hm
  obtain ⟨hk,ho⟩ := (window_mem hx hy).mp (window_optimum_mem hf)
  exact ⟨hk,(window_optimum_iff hf).mpr ((window_mem hx hy).mpr
    ⟨by omega,window_feasible X Y hx hy hm⟩),ho⟩

theorem window_optimal_scales (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (d : ℝ), m ≤ n → (m:ℝ)+d=n →
      ((1+d)^5 ≤ n → C * √(n/(1+d)) ≤ (windowOptimum X Y n m:ℝ)) ∧
      ((n:ℝ) ≤ (1+d)^5 → 1 ≤ d →
        C*(1+n/d^3) ≤ (windowOptimum X Y n m:ℝ)) := by
  obtain ⟨C,hC,h⟩ := window_min_lower hx hy hX hY hne
  refine ⟨min C (C/(C+8)),lt_min hC (by positivity),?_⟩
  intro n m d hm hd
  have hn : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hd₀ : 0 < 1+d := by linarith
  have hlow := h n m d hm hd (window_nonempty hx hy hm)
  constructor
  · intro h₅
    have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) h₅
    rw [min_eq_left ((window_compare hn' hd₀).mpr h₅)] at hlow
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hlow
  intro h₅ hd'
  have hk : 1 ≤ (windowOptimum X Y n m:ℝ) := by exact_mod_cast (window_attained hx hy hm).1
  have hd'' : 0 < d := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    (window_cubic_lower (by positivity) hd' h₅ hk hC hlow)

end QuantumCommon
