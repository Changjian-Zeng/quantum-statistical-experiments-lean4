import NxScheduleDrive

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

theorem schedule_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective X) (hσ : IsFaithfulState σ)
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (hpos : 0 < asymptoticRateOf (plainBlocks X Y))
    (he : CanEncode (ScheduleProj Y)) (hs : Supplied (ScheduleProj Y) Y)
    (hr : 0 < r) (hf : ENNReal.ofReal r < freeRate X Y) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ (1+η)*n ∧
      plainBlocks X Y N ⌊r*n⌋₊ := by
  have stable := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  obtain ⟨c,_,hc⟩ := (positive_iff_one stable).mp hpos
  have ht := positive_support hx hy ((ENNReal.ofReal_pos.mpr hr).trans hf)
  obtain ⟨C,κ,hC,hκ,hcal⟩ := return_calibrated hx hi hy ht
  obtain ⟨β,ρ,ε,hβ,hρ,hε,hε',hκ',hcnt⟩ := limit_choice c hr hη hC hκ
  obtain ⟨b₀,e,he₀,he₁,h⟩ := schedule_drive hx hy hi hσ ho hpos he hs hr hf
    hc hβ hρ hε hε'
  have hd : 2*e+2*ε ≤ κ := by linarith only [hκ',he₁]
  filter_upwards [hcnt (Fintype.card T) b₀,h] with n hn h'
  obtain ⟨b,V,hb,hv,hs',hd',hp⟩ := h'
  obtain ⟨a,ha,hf'⟩ := hcal V (2*e+2*ε) (by positivity) hd hv hs' hd' ⌊r*n⌋₊
  obtain ⟨hN,hN'⟩ := hn he₀.le he₁ hb ha
  exact ⟨_,hN,hN',hf' _ hp⟩

end NoncommutingTargetRates
