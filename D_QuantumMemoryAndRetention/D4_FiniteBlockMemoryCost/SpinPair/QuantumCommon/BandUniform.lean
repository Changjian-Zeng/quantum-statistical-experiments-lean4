import QuantumCommon.SourceTest
import QuantumCommon.BandWindow

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

theorem band_uniform {ρ γ κ α₀ c : ℝ}
    (hr : ρ < 1) (hg : 0 < γ) (hk : 0 ≤ κ) (ha : α₀ < 1/2) (hc : 0 < c) :
    ∃ (R : ℕ) (M : ℝ), 16384 ≤ M ∧
    ∀ {n m b : ℕ} {p q T t v B w K J L α x y a : ℝ} {ε : Bool → ℝ},
    p/(1-p) ≤ ρ → q/(1-q) ≤ ρ → n ≤ 2*m → m ≤ n →
    0 < b → 1 ≤ B → B ≤ 2*b → 1 ≤ w → 32*K ≤ w → M*w^3 ≤ n →
    J ≤ K/w^3 → (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ L →
    α ≤ α₀ → (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    t ≤ T-(n:ℝ)/w^2 → v ≤ T-(n:ℝ)/w^2 →
    bandWindows m p q x y t v a L (c/4*L) (κ*L) α γ B R ⌊(n:ℝ)/w^2/2⌋₊ →
    bandTest n m b p q x y t v a L c R ε := by
  let C := 8*exp (1/(4*γ))
  let V := exp 1*(2*C/(1-ρ)+1)
  have hV : V ≤ (1 + √V)^2 := by
    have hv : 0 ≤ V := by
      have := sub_pos.mpr hr
      unfold V C
      positivity
    nlinarith [Real.sqrt_nonneg V, Real.sq_sqrt hv]
  obtain ⟨R,M,hM,h⟩ := source_uniform_test (C := C) (c := c) (u := c/4) (e := c/8)
    hr (by unfold C; positivity) (by positivity) hk (by positivity) ha (by linarith)
    (le_add_of_nonneg_right (sqrt_nonneg _)) hV
  refine ⟨R,M,hM,?_⟩
  intro n m b p q T t v B w K J L α x y a ε hp hq hm hm' hb hB hB' hw hK hn hJ hL hα hε hT ht hv hwins
  obtain ⟨hcen,hlo,hhi⟩ := band_windows hg hB hwins
  have hG : 4*exp (1/(4*γ))*B ≤ C*b := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hB' (exp_pos (1/(4*γ))).le]
  exact h hp hq hm hm' hb hG hw hK hn hJ hL hα hε hT ht hv hcen hlo hhi

end QuantumCommon
