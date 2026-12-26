import QuantumCommon.SourceWindow
import QuantumCommon.SourceRows

/-! Uniform row estimates with two directional errors and a common integer truncation. -/
namespace QuantumCommon
open Real

theorem source_uniform {ρ C D e u κ α₀ c : ℝ}
    (hr : ρ < 1) (hC : 0 ≤ C) (he : 0 < e) (hk : 0 ≤ κ)
    (ha : α₀ < 1/2) (hc : 2*e + u < c)
    (hD : exp 1*(2*C/(1-ρ)+1) ≤ D^2) :
    ∃ (R : ℕ) (M : ℝ), 16384 ≤ M ∧
    ∀ {n m : ℕ} {p q T t v b G w K J L α : ℝ} {ε : Bool → ℝ},
    p/(1-p) ≤ ρ → q/(1-q) ≤ ρ → n ≤ 2*m → m ≤ n →
    1 ≤ b → G ≤ C*b → 1 ≤ w → 32*K ≤ w → M*w^3 ≤ n →
    J ≤ K/w^3 → (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ L →
    α ≤ α₀ → (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    let s := (n:ℝ)/w^2
    let N := ⌊s/2⌋₊
    t ≤ T-s → v ≤ T-s →
    R ≤ N ∧ (N:ℝ) ≤ s/2 ∧ 0 < L ∧
    bandRow n m p t (ε false) N (D*√b) (e*L*√b) G ∧
    bandRow n m q v (ε true) N (D*√b) (e*L*√b) G ∧
    2*(e*L*√b)*√b + 2*(κ*L*(D*√b)*(D*√b))*waveRatio α^(R+1)/(1-waveRatio α)^2 +
      u*L*√b*√b ≤ L*(c*b) := by
  obtain ⟨R,hR⟩ := source_cut_uniform D hk ha hc
  let M := max 16384 (max (2*(R:ℝ)) (4*(log (4/(1-ρ)+1) - 2*log e + 1)))
  have hM : 16384 ≤ M := le_max_left _ _
  refine ⟨R,M,hM,?_⟩
  intro n m p q T t v b G w K J L α ε hp hq hm hm' hb hg hw hK hn hJ hL hα hε hT s N ht hv
  have hMw : 2*(R:ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMe : 4*(log (4/(1-ρ)+1) - 2*log e + 1) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hRN,hN,hs,hz⟩ := source_window_floor hw hM hn hm' hK hr he hb hMw hMe
  have hE := hz J hJ L hL
  have hn' := (source_window_size hw hM hn).1
  have hw' := zero_lt_one.trans_le hw
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨hlow,_,hx⟩ := source_rows hp hq hr hm hb hC hg (hε false) (hT false) ht hv hN hs
    hD hE hk hl.le hα ha (hR R le_rfl α₀ le_rfl)
  exact ⟨hRN,hN,hl,hlow,source_row hq hr hm hb hC hg (hε true) (hT true) hv hN hs hD hE,hx⟩

end QuantumCommon
