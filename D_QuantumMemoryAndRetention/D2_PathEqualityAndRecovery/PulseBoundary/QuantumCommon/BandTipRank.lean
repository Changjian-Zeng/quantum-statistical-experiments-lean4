import QuantumCommon.BandTipChart

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

set_option maxHeartbeats 1000000 in
theorem band_tip_rank (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < x ∧ 0 < y ∧
    x^2+y^2=1 ∧ ∀ ℓ η γ κ α₀ c : ℝ,
    0 < ℓ → 0 < η → 0 < γ → 0 ≤ κ → α₀ < 1/2 → 0 < c →
    ∃ (a b r : ℝ) (L M : ℝ) (R : ℕ) (P : ℝ), 0 < a ∧ 0 < b ∧ 0 < r ∧ r < 1/2 ∧
    a*spinSlope p=ℓ ∧ b*spinSlope q=1 ∧ (a+b)*spinSlope r=ℓ+1-2*targetRoot y ℓ ∧
    0 < L ∧ 0 < M ∧ 16384 ≤ P ∧
    ∀ (n m k : ℕ) (d w D s : ℝ),
    0 < m → n ≤ 2*m → (m:ℝ)+d=n → 0 ≤ d → d ≤ w → 1 ≤ w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) → 1 ≤ k →
    let H := 1/4 * min (n/w^2) (Real.sqrt (n*w))
    let T := n*bandLevel p q y a b r ℓ
    (P < n/w^3 → bandTipChart n m p q x y η L M γ κ α₀ w H (T-n/w^2) s c T
      (bandWidth a b ℓ w) R) →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    spinOriginal X Y hx hy n m k ε →
      bandConstant D s c P * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,h⟩ := band_rank X Y hx hy hX hY hne
  refine ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,?_⟩
  intro ℓ η γ κ α₀ c hℓ hη hg hk ha hpos
  obtain ⟨L,M,R,P,hL,hM,hP,hr⟩ :=
    band_reduce hp hp' hq hq' hu hv hc hη hg hk ha hpos
  obtain ⟨a,b,r,ha',hb',hr₀,hr₁,haℓ,hbℓ,hz⟩ := band_levels hp hp' hq hq' hu hv hc hℓ
  let P' := max P (8*bandLevel p q y a b r ℓ)
  have hpmax : P ≤ P' := le_max_left _ _
  refine ⟨a,b,r,L,M,R,P',ha',hb',hr₀,hr₁,haℓ,hbℓ,hz,hL,hM,hP.trans hpmax,?_⟩
  intro n m k d w D s hm hn he hd hd' hw hD hs hwd hk' H T hchart ε hε hT hfull
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  have hw' := lt_of_lt_of_le zero_lt_one hw
  obtain ⟨l,t,hg',hb⟩ := h n m k d w H D s P' c (T-n/w^2) (hm.trans_le hmn) hm he hd hw'
    hD hs hwd rfl (by linarith) hpos hk'
  apply hb ε _ hfull
  intro hhi
  have hlarge := ((lt_div_iff₀ (pow_pos hw' 3)).mp hhi).le
  have hsup := band_support hp hp' hq hq' hu hv hc hr₀ hr₁ ha' hb' hℓ haℓ hbℓ hz hm hmn
    (by linarith) hw (hP.trans hpmax) (le_max_right _ _) hlarge
  exact hr hm hn hmn hw ((mul_le_mul_of_nonneg_right hpmax (by positivity)).trans hlarge)
    hg' hε hT (band_tip_chart hp hp' hq hq' hu hv hc hsup (hchart hhi))

end QuantumCommon
