import NxScheduleStep

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n b b₀ c h l g t N : ℕ} {r η C κ β ρ ε e d a s L : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Preorder T] {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D}
    {u : T} {γ : T → ℝ} {p : T → (Unit ⊕ T) → ℝ}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem schedule_drive (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective X) (hσ : IsFaithfulState σ)
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (hpos : 0 < asymptoticRateOf (plainBlocks X Y))
    (he : CanEncode (ScheduleProj Y)) (hs : Supplied (ScheduleProj Y) Y)
    (hr : 0 < r) (hf : ENNReal.ofReal r < freeRate X Y)
    (hc : plainBlocks X Y c 1)
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ (b₀ : ℕ) (e : ℝ), 0 < e ∧ e ≤ ε ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (b : ℕ) (V : T → Sq D), (b:ℝ) ≤ ρ*⌊r*n⌋₊ ∧
      (∀ i, IsQuantumState (V i)) ∧
      (∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      (∀ i, ‖Y i - V i‖ ≤ 2*e+2*ε) ∧
      plainBlocks X V (b₀*(2*Fintype.card T)+n+b*c+⌈β*n⌉₊) ⌊r*n⌋₊ := by
  obtain ⟨a,ha,hp⟩ := return_report hx hi hβ hr
  obtain ⟨γ,u,s,δ,L,hd,hL,hw⟩ := schedule_ready hy he hs ha hρ hε
  obtain ⟨b₀,_,_,hΩ⟩ := support_completion hx hy hpos hσ hr hf hd L
  have hε₀ : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ e : ℝ in 𝓝[>] 0, e < ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)
  obtain ⟨e,he₀,he₁,hΦ⟩ := (hε₀.and (hε₁.and hΩ)).exists
  have ht := positive_support hx hy ((ENNReal.ofReal_pos.mpr hr).trans hf)
  have hm : Tendsto (fun n : ℕ => ⌊r*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  refine ⟨b₀,e,he₀,he₁.le,?_⟩
  filter_upwards [hp,hm.eventually hw,hΦ] with n hp' hw' hΦ'
  let m := ⌊r*n⌋₊
  let N := b₀*(2*Fintype.card T)+n
  obtain ⟨p,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := hp'
  obtain ⟨b,g,hm',hb,hv,hw₁,hw₂⟩ := hw'
  obtain ⟨Φ,hΩ'⟩ := hΦ'
  let Ω i := Φ.apply (tensorPowerMat (X i) N)
  have hmain : Exact (fun i => tensorPowerMat (X i) N) Ω := ⟨Φ,fun _ => rfl⟩
  have hdir (i j : T) (h : Rep p i j ≠ 0) : j ≤ i := (ho j i).mpr (ht j i (hp₂ i j h))
  obtain ⟨V,hv',hs',hn,heq⟩ := schedule_step hx hy hσ.isQuantumState ho hy
    ((plain_one_iff X Y c).mp hc) hmain (fun i => (hΩ' i).2.1)
    (fun i => (hΩ' i).2.2.1) he₀.le (he₁.trans hε').le hm' hv hw₁ hw₂ hL
    hp₀ hp₁ hdir (hp₃ m (Nat.floor_le (by positivity))).1 hp₄
  exact ⟨b,V,hb,hv',hs',hn,heq⟩

end NoncommutingTargetRates
