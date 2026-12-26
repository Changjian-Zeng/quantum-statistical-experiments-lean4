import QuantumCommon.BandRows
import QuantumCommon.SourceScale
import QuantumCommon.SourceThreshold

/-! Two actual row estimates and their shared scalar truncation inequality. -/
namespace QuantumCommon
open Real

variable {n m N R : ℕ} {p q ρ C b D G T S ε t w e J u κ α α₀ c : ℝ}

theorem source_row (hp : p/(1-p) ≤ ρ) (hr : ρ < 1)
    (hm : n ≤ 2*m) (hb : 1 ≤ b) (hC : 0 ≤ C) (hg : G ≤ C*b)
    (hε : 0 ≤ ε) (he : ε ≤ exp (-T)) (ht : t ≤ T-S)
    (hN : (N:ℝ) ≤ S/2) (hs : √n*exp (-S/2) ≤ 1)
    (hD : exp 1*(2*C/(1-ρ)+1) ≤ D^2)
    (hE : 2*((m:ℝ)+1)*exp (-(N:ℝ))/(1-ρ) + √n*exp (-S) ≤ (e*J*√b)^2) :
    bandRow n m p t ε N (D*√b) (e*J*√b) G :=
  ⟨hε, source_pay_scale hp hr hm hb hC hg he ht hN hs hD, source_pay_card hp hr hm he ht hE⟩

theorem source_rows (hp : p/(1-p) ≤ ρ) (hq : q/(1-q) ≤ ρ) (hr : ρ < 1)
    (hm : n ≤ 2*m) (hb : 1 ≤ b) (hC : 0 ≤ C) (hg : G ≤ C*b)
    (hε : 0 ≤ ε) (he : ε ≤ exp (-T)) (ht : t ≤ T-S) (hw : w ≤ T-S)
    (hN : (N:ℝ) ≤ S/2) (hs : √n*exp (-S/2) ≤ 1)
    (hD : exp 1*(2*C/(1-ρ)+1) ≤ D^2)
    (hE : 2*((m:ℝ)+1)*exp (-(N:ℝ))/(1-ρ) + √n*exp (-S) ≤ (e*J*√b)^2)
    (hk : 0 ≤ κ) (hJ : 0 ≤ J) (ha : α ≤ α₀) (ha' : α₀ < 1/2)
    (hc : 2*e + 2*κ*D^2*waveRatio α₀^(R+1)/(1-waveRatio α₀)^2 + u ≤ c) :
    bandRow n m p t ε N (D*√b) (e*J*√b) G ∧
    bandRow n m q w ε N (D*√b) (e*J*√b) G ∧
    2*(e*J*√b)*√b + 2*(κ*J*(D*√b)*(D*√b))*waveRatio α^(R+1)/(1-waveRatio α)^2 +
      u*J*√b*√b ≤ J*(c*b) := by
  refine ⟨source_row hp hr hm hb hC hg hε he ht hN hs hD hE,
    source_row hq hr hm hb hC hg hε he hw hN hs hD hE, ?_⟩
  have hb' := zero_le_one.trans hb
  exact source_scale hb' hk hJ ha ha' le_rfl
    (by rw [mul_assoc (u*J), ← sq, Real.sq_sqrt hb']) hc

end QuantumCommon
