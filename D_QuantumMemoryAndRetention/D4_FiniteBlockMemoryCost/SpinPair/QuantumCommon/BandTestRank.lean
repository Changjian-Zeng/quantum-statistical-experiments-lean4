import QuantumCommon.BandSingleRank
import QuantumCommon.BandScalarTests

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000 in
theorem band_test_rank (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < x ∧ 0 < y ∧
    x^2+y^2=1 ∧ ∀ ℓ η γ κ α₀ c B : ℝ,
    0 < ℓ → 0 < η → 0 < γ → 0 < κ → α₀ < 1/2 → 0 < c → 0 ≤ B →
    ∃ (a b r : ℝ) (L M : ℝ) (R : ℕ) (P : ℝ), 0 < a ∧ 0 < b ∧ 0 < r ∧ r < 1/2 ∧
    a*spinSlope p=ℓ ∧ b*spinSlope q=1 ∧ (a+b)*spinSlope r=ℓ+1-2*targetRoot y ℓ ∧
    0 < L ∧ 0 < M ∧ 16384 ≤ P ∧
    ∀ (n m k : ℕ) (d w D s : ℝ),
    0 < m → n ≤ 2*m → (m:ℝ)+d=n → 0 ≤ d → d ≤ w → 1 ≤ w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) → 1 ≤ k →
    let H := 1/4 * min (n/w^2) (Real.sqrt (n*w))
    let T := n*bandLevel p q y a b r ℓ
    (P < n/w^3 → bandScalarTests n m p q x y η L M γ κ α₀ w H (T-n/w^2) s c T
      (bandWidth a b ℓ w) B R) →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    spinOriginal X Y hx hy n m k ε →
      bandConstant D s c P * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,h⟩ := band_single_rank X Y hx hy hX hY hne
  refine ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,?_⟩
  intro ℓ η γ κ α₀ c B hℓ hη hg hk ha hpos hB
  obtain ⟨a,b,r,L,M,R,P,ha',hb',hr₀,hr₁,haℓ,hbℓ,hz,hL,hM,hP,hr⟩ :=
    h ℓ η γ κ α₀ c B hℓ hη hg hk.le ha hpos hB
  refine ⟨a,b,r,L,M,R,P,ha',hb',hr₀,hr₁,haℓ,hbℓ,hz,hL,hM,hP,?_⟩
  intro n m k d w D s hm hn he hd hd' hw hD hs hwd hk' H T hchart
  apply hr n m k d w D s hm hn he hd hd' hw hD hs hwd hk'
  intro hhi
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (hm.trans_le hmn)
  have hW : 1 ≤ √((n:ℝ)*w) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hn' hw)
  exact ((band_top_iff_scalar_tests hm (zero_lt_one.trans_le hw) hW hpos hk hg).mpr
    (hchart hhi)).2

end QuantumCommon
