import QuantumCommon.BandReduce

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

set_option maxHeartbeats 1000000 in
theorem band_critical (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < x ∧ 0 < y ∧
    x^2+y^2=1 ∧ ∀ η γ κ α₀ c : ℝ,
    0 < η → 0 < γ → 0 ≤ κ → α₀ < 1/2 → 0 < c →
    ∃ (L M : ℝ) (R : ℕ) (P : ℝ), 0 < L ∧ 0 < M ∧ 16384 ≤ P ∧
    ∀ (n m k : ℕ) (d w D s z T : ℝ),
    0 < m → n ≤ 2*m → (m:ℝ)+d=n → 0 ≤ d → 1 ≤ w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) → 1 ≤ k →
    let H := 1/4 * min (n/w^2) (Real.sqrt (n*w))
    (P < n/w^3 → bandChart n m p q x y η L M γ κ α₀ w H z s c T R) →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    spinOriginal X Y hx hy n m k ε →
      bandConstant D s c P * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,h⟩ := band_rank X Y hx hy hX hY hne
  refine ⟨p,q,x,y,hp,hp',hq,hq',hu,hv,hc,?_⟩
  intro η γ κ α₀ c hη hg hk ha hpos
  obtain ⟨L,M,R,P,hL,hM,hP,hr⟩ :=
    band_reduce hp hp' hq hq' hu hv hc hη hg hk ha hpos
  refine ⟨L,M,R,P,hL,hM,hP,?_⟩
  intro n m k d w D s z T hm hn he hd hw hD hs hwd hk' H hchart ε hε hT hfull
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  have hw' := lt_of_lt_of_le zero_lt_one hw
  obtain ⟨a,t,hg',hb⟩ := h n m k d w H D s P c z (hm.trans_le hmn) hm he hd hw'
    hD hs hwd rfl (by linarith) hpos hk'
  exact hb ε (fun hhi => hr hm hn hmn hw
    ((lt_div_iff₀ (pow_pos hw' 3)).mp hhi).le hg' hε hT (hchart hhi)) hfull

end QuantumCommon
