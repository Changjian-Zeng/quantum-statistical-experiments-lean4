import NcRep
import DcInitial

namespace NoncommutingTargetRates
open Matrix Finset Filter QuantumCommon BlockDiagMemory
open scoped Matrix.Norms.Operator
variable {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    {X : T → Matrix I I ℂ}

theorem rep_exponential (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧
      (∀ m : ℕ, (m:ℝ) ≤ r*n → ∀ i, ‖Rep p - 1‖ + Fail p i ≤ Real.exp (-a*m)) ∧
      (∀ i j, Rep p i j ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) ⌈β * n⌉₊)
        (fun i => diagonal (fun j => (p i j : ℂ))) := by
  obtain ⟨c,hc,hw⟩ := DirectionalCalibration.directional_report hx hi hβ
  refine ⟨c / (2*r), by positivity, ?_⟩
  filter_upwards [hw,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/c))]
    with n hn hsize
  obtain ⟨p,hp,hs,hd,hrg,hp'⟩ := hn
  refine ⟨p,hp,hs,?_,hrg,hp'⟩
  intro m hm i
  obtain ⟨h₁,h₂⟩ := rep_dist hp hs (Real.exp_pos _).le hd
  have hbig : 3 ≤ Real.exp (c*n/2) := by
    linarith [Real.add_one_le_exp (c*n/2),(div_le_iff₀ hc).mp hsize]
  calc
    _ ≤ 3 * Real.exp (-c*n) := by linarith [h₂ i]
    _ ≤ Real.exp (c*n/2) * Real.exp (-c*n) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp,neg_mul,neg_mul,← mul_div_right_comm]
      have hl : c * (m:ℝ) / (2*r) ≤ c * n / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hm hc.le]
      linarith

end NoncommutingTargetRates
