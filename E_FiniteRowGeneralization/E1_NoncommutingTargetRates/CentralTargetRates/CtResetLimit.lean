import CtResetActive

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

open scoped Classical
scoped notation "SlotApprox" => (fun {τ K L : Type} [Fintype K] [DecidableEq K] [Fintype L]
    (Y : τ → Sq K) (B : L → Sq K) (γ ε : ℝ) (i : τ) =>
  ∑ a, ((SlotTotal Y B ε i)⁻¹ * SlotLive Y B i a) •
    ((1-γ) • (B a * mixedRows Y (WhiteState K) (1-ε) i) +
      γ • (SlotWeight Y B ε i a • SlotWhite (B a))))

theorem slot_approx_zero (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i)) (i : T) :
    SlotApprox Y B 0 0 i = Y i := by
  have h₀ : ∑ a, B a * Y i = Y i := by rw [← Matrix.sum_mul,hs.sum,Matrix.one_mul]
  refine Eq.trans ?_ h₀
  refine sum_congr rfl fun a _ => ?_
  rw [live_prior hs hy]
  by_cases h : B a * Y i = 0 <;> simp [mixedRows,h]

theorem slot_approx_close [Fintype T] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ‖SlotApprox Y B γ ε i - Y i‖ ≤ δ := by
  have h : ∀ᶠ x : ℝ × ℝ in 𝓝 ((0:ℝ), (0:ℝ)), ∀ i, ‖SlotApprox Y B x.1 x.2 i - Y i‖ ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun x : ℝ × ℝ => SlotApprox Y B x.1 x.2 i) (0,0) := by
      have hn : SlotTotal Y B 0 i ≠ 0 := by rw [live_prior hs hy]; norm_num
      unfold mixedRows
      fun_prop (disch := exact hn)
    have he : Tendsto (fun x : ℝ × ℝ => SlotApprox Y B x.1 x.2 i) (𝓝 (0,0)) (𝓝 (Y i)) := by
      simpa only [slot_approx_zero hs hy] using hc.tendsto
    exact (he.eventually (Metric.ball_mem_nhds (Y i) hδ)).mono fun x hx =>
      (show ‖SlotApprox Y B x.1 x.2 i - Y i‖ < δ by simpa [Metric.mem_ball,dist_eq_norm] using hx).le
  rw [nhds_prod_eq] at h
  have hh := h.curry.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₀ : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ := self_mem_nhdsWithin
  have h₁ : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨γ,hγ,hγ',hg⟩ := (h₀.and (h₁.and hh)).exists
  exact ⟨γ,hγ,hγ',hg.filter_mono nhdsWithin_le_nhds⟩

theorem slot_approx_sum (Y : T → Sq J) (B : D → Sq J) (γ ε : ℝ) (i : T) (ρ : D → Sq J)
    (hρ : ∀ a, IsQuantumState (ρ a))
    (h : ∀ a, B a * mixedRows Y (WhiteState J) (1-ε) i = (SlotWeight Y B ε i a : ℂ) • ρ a) :
    SlotApprox Y B γ ε i =
      ∑ a, SlotProb Y B ε i a • LocalDepol γ (SlotWhite (B a)) (ρ a) := by
  refine sum_congr rfl fun a _ => ?_
  rw [h,Complex.coe_smul]
  dsimp only
  rw [(hρ a).2,one_smul]
  module

end CentralTargetRates
