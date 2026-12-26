import QuantumCommon.ArcUniformPlan
import QuantumCommon.ArcGrid

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

set_option maxHeartbeats 1700000 in
theorem arc_uniform_fixed (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) {p q x y u v ℓ a b r : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : 0 < x) (hv : 0 < y) (hc : x^2+y^2=1) (hxy : arcBasis X Y p q x y)
    (hh : arcTie p q x y u v ℓ a b r)
    (η B : ℝ) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∀ γ κ α₀ c : ℝ, 0 < γ → 0 < κ → α₀ < 1/2 → 0 < c →
    ∃ (R : ℕ) (P : ℝ), 16384 ≤ P ∧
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
  obtain ⟨_,_,_,_,_,hℓ,ha',hb',hr₀,hr₁,haℓ,hbℓ,hz,_⟩ := hh
  obtain ⟨L,M,hL,hM,hplan⟩ :=
    arc_uniform_plan hp hp' hq hq' hu hv hc hη
  obtain ⟨U,V,hU,hV,hclose⟩ := band_top_chart hu hv hc hη
    (spin_slope_pos hp hp') (spin_slope_pos hq hq') hB hL M
  refine ⟨U,V,hU,hV,?_⟩
  intro γ κ α₀ c hg hk ha hpos
  obtain ⟨R,P,hP,hr⟩ := hplan γ κ α₀ c hg hk.le ha hpos
  let P' := max P (max (2*(R:ℝ)) (8*bandLevel p q y a b r ℓ))
  have hpmax : P ≤ P' := le_max_left _ _
  refine ⟨R,P',hP.trans hpmax,?_⟩
  intro n m k d w D s hm hn he hd hd' hw hD hs hwd hk' H T hchart ε hε hT hfull
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  have hw' := lt_of_lt_of_le zero_lt_one hw
  obtain ⟨l,t,hg',hb⟩ := arc_grid X Y hx hy hp hp' hq hq' hc hxy n m k d w H D s P' c (T-n/w^2) (hm.trans_le hmn) hm hd hw'
    hD hs hwd rfl (by linarith) hpos hk'
  refine hb ε ?_ hfull
  intro hhi
  have hlarge := ((lt_div_iff₀ (pow_pos hw' 3)).mp hhi).le
  have hsup := band_support hp hp' hq hq' hu hv hc hr₀ hr₁ ha' hb' hℓ haℓ hbℓ hz hm hmn
    (by linarith) hw (hP.trans hpmax) ((le_max_right _ _).trans (le_max_right _ _)) hlarge
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (hm.trans_le hmn)
  have hW : 1 ≤ √((n:ℝ)*w) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hn' hw)
  have htop := (band_top_iff_scalar_tests hm hw' hW hpos hk hg).mpr (hchart hhi)
  exact hr hm hn hmn hw ((mul_le_mul_of_nonneg_right hpmax (by positivity)).trans hlarge)
    hg' hε hT (band_tip_chart hp hp' hq hq' hu hv hc hsup
      (hclose (by unfold H; positivity) hw'.le htop))


end QuantumCommon
