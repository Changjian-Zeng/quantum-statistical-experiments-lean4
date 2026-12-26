import QuantumCommon.SourceUniform
import QuantumCommon.BandTest

/-! Reduction of the row test to three angular estimates on a common cubic window. -/
namespace QuantumCommon
open Real

theorem source_uniform_test {ρ C D e u κ α₀ c : ℝ}
    (hr : ρ < 1) (hC : 0 ≤ C) (he : 0 < e) (hk : 0 ≤ κ) (hu : 0 ≤ u)
    (ha : α₀ < 1/2) (hc : 2*e + u < c) (hD₀ : 1 ≤ D)
    (hD : exp 1*(2*C/(1-ρ)+1) ≤ D^2) :
    ∃ (R : ℕ) (M : ℝ), 16384 ≤ M ∧
    ∀ {n m b : ℕ} {p q T t v G w K J L α x y a : ℝ} {ε : Bool → ℝ},
    p/(1-p) ≤ ρ → q/(1-q) ≤ ρ → n ≤ 2*m → m ≤ n →
    0 < b → G ≤ C*b → 1 ≤ w → 32*K ≤ w → M*w^3 ≤ n →
    J ≤ K/w^3 → (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ L →
    α ≤ α₀ → (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    let s := (n:ℝ)/w^2
    let N := ⌊s/2⌋₊
    t ≤ T-s → v ≤ T-s →
    bandCentral m p q x y t v a L R →
    bandLow m p q x y t v a (u*L) R →
    bandHigh m p q x y t v G (κ*L) α R N →
    bandTest n m b p q x y t v a L c R ε := by
  obtain ⟨R,M,hM,h⟩ := source_uniform hr hC he hk ha hc hD
  refine ⟨R,M,hM,?_⟩
  intro n m b p q T t v G w K J L α x y a ε hp hq hm hm' hb hg hw hK hn hJ hL hα hε hT
    s N ht hv hcen hlow hhigh
  obtain ⟨hRN,_,hl,hrow,hrow',hx⟩ := h hp hq hm hm' (by exact_mod_cast hb : 1 ≤ (b:ℝ))
    hg hw hK hn hJ hL hα hε hT ht hv
  have hD' := zero_le_one.trans hD₀
  refine ⟨N,√b,D*√b,e*L*√b,G,κ*L,α,u*L,hRN,lt_of_le_of_lt hα ha,
    Real.sqrt_nonneg _,by positivity,by positivity,by positivity,by positivity,?_,?_,
    hrow,hrow',hcen,hlow,hhigh,hx⟩
  · exact (Real.sq_sqrt (Nat.cast_nonneg b)).symm.le
  · exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_mul_of_one_le_left
      (Real.sqrt_nonneg _) hD₀) 2

end QuantumCommon
