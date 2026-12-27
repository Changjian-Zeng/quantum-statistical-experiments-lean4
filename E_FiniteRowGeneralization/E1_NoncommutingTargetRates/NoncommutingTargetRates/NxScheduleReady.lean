import NxScheduleBase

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

omit [DecidableEq T] in
theorem schedule_ready (hy : ∀ i, IsQuantumState (Y i))
    (he : CanEncode P) (hs : Supplied P Y) (ha : 0 < a) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (γ : T → ℝ) (u : T) (s δ L : ℝ), 0 < δ ∧
      (∀ i, ∀ d : ℕ, d ≤ Fintype.card D → 1 + Real.log (γ i / d)⁻¹ ≤ L) ∧
      ∀ᶠ m : ℕ in atTop, let l := ⌊δ*m⌋₊
        ∃ b g : ℕ, 3 ≤ m ∧ (b:ℝ) ≤ ρ*m ∧
        PathReady T D m l g (Fintype.card T) a ε γ u s ∧ EncodersAt P m l g ∧
        SuppliedAt P Y m l b g := by
  obtain ⟨γ,u,s,hc⟩ := choice_parameters T D (Fintype.card T) ha hε
  obtain ⟨L,hL⟩ := chain_exp_bound D γ
  obtain ⟨δ₁,h₁,hw⟩ := he s hc.cap_pos
  have hv := lt_min hρ hc.cap_pos
  obtain ⟨δ₂,h₂,hf⟩ := hs _ hv
  let δ := min s (min δ₁ δ₂)
  have hd : 0 < δ := lt_min hc.cap_pos (lt_min h₁ h₂)
  refine ⟨γ,u,s,δ,L,hd,hL,?_⟩
  filter_upwards [choice_ready hc ha le_rfl,hw,hf,eventually_ge_atTop 3] with m hr h₃ h₄ hm
  let l := ⌊δ*m⌋₊
  let g := ⌊s*m⌋₊
  have hl {x : ℝ} (hx : δ ≤ x) : (l:ℝ) ≤ x*m :=
    (Nat.floor_le (by positivity : 0 ≤ δ*m)).trans
      (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  obtain ⟨g₁,hg₁,hw'⟩ := h₃ l (hl ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b,g₂,hb,hg₂,hf'⟩ := h₄ l (hl ((min_le_right _ _).trans (min_le_right _ _)))
  have hg : (g:ℝ) ≤ m*s := by
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hc.cap_pos.le (Nat.cast_nonneg _))
  have hb' : (b:ℝ) ≤ ρ*m := hb.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hg' : (g₂:ℝ) ≤ s*m := hg₂.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  exact ⟨b,g,hm,hb',hr l g (Nat.le_floor (hl (min_le_left _ _))) hg,
    hw'.mono (Nat.le_floor hg₁),hf'.pad hy le_rfl (Nat.le_floor hg')⟩

end NoncommutingTargetRates
