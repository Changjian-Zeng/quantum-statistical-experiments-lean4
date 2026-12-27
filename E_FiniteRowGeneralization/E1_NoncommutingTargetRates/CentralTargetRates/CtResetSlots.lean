import CtResetData

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

open scoped Classical
variable [Nonempty J]

theorem assemble_slots (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {γ ε p : ℝ} (hg : 0 < γ) (hg' : γ < 1) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hp : 0 < p) (hf : ∀ i a, B a * Y i ≠ 0 → 2*p ≤ SlotDim (B a * Y i)) :
    ∃ ρ, SlotPrep Y B (WhiteState J) γ ε p (SlotWeight Y B ε) (SlotProb Y B ε) ρ
      (SlotApprox Y B γ ε) := by
  let ρ (i : T) (a : D) := (SlotWeight Y B ε i a)⁻¹ •
    (B a * mixedRows Y (WhiteState J) (1-ε) i)
  let π := SlotProb Y B ε
  have hc := conditional_state hs hy he he'
  have hρ (i : T) (a : D) : IsQuantumState (ρ i a) := (hc i a).1
  have hfix (i : T) (a : D) : B a * ρ i a = ρ i a := (hc i a).2.1
  have hz (i : T) (a : D) : B a * mixedRows Y (WhiteState J) (1-ε) i =
      (SlotWeight Y B ε i a : ℂ) • ρ i a := (hc i a).2.2
  let R (i : T) (a : D) := LocalDepol γ (SlotWhite (B a)) (ρ i a)
  have hR (i : T) (a : D) : IsQuantumState (R i a) :=
    depol_state (hρ i a) (slot_white hs a) hg hg'
  have hv (i : T) : SlotApprox Y B γ ε i = ∑ a, π i a • R i a :=
    slot_approx_sum Y B γ ε i (ρ i) (hρ i) (hz i)
  have hπ := live_prob hs hy he he'
  have hl (i : T) (a : D) (ha : B a * Y i ≠ 0) : p ≤ π i a :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (hf i a ha) |>.trans ((hπ i).2.2.2 a ha).1
  refine ⟨ρ,rfl,⟨he,he'⟩,mixedRows_faithful hy (white_faithful J)
    ⟨by linarith,by linarith⟩,noisy_pos hs hy he he',fun i => noisy_sum hs hy i ε,
    inactive_total hs hy he he',fun i => (hπ i).1,fun i => (hπ i).2.1,
    fun i => (hπ i).2.2.1,hl,?_,hρ,hfix,?_,?_,?_,?_,hv⟩
  · intro i
    have h := live_total hs hy he he' i
    exact ⟨_,h.1,h.2,fun a ha => ((hπ i).2.2.2 a ha).2⟩
  · intro i a
    rw [noisy_cut hs]
    exact hz i a
  · intro i
    have hsum := congrArg (fun M => M * mixedRows Y (WhiteState J) (1-ε) i) hs.sum
    dsimp only at hsum
    rw [Matrix.sum_mul,Matrix.one_mul] at hsum
    refine hsum.symm.trans (sum_congr rfl fun a _ => ?_)
    rw [hz,Complex.coe_smul]
  · intro i
    rw [hv]
    exact weighted_state (hR i) (hπ i).1 (hπ i).2.1
  · intro i
    rw [hv]
    exact slot_support hs i (R i) (hπ i).1 (hπ i).2.2.1
      (fun a ha => hp.trans_le (hl i a ha)) (hR i)
      (fun a => depol_range hs a (hρ i a) (hfix i a) hg hg')

theorem prepare_slots [Fintype T] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : Sq J, IsFaithfulState σ ∧ ∃ γ p : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < p ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ z π ρ V, SlotPrep Y B σ γ ε p z π ρ V ∧
        ∀ i, ‖V i - Y i‖ ≤ δ := by
  obtain ⟨γ,hg,hg',h⟩ := slot_approx_close hs hy hδ
  obtain ⟨p,hp,hf⟩ := active_floor hs hy
  refine ⟨WhiteState J,white_faithful J,γ,p,hg,hg',hp,?_⟩
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h₁,h] with ε he he' hclose
  obtain ⟨ρ,hρ⟩ := assemble_slots hs hy hg hg' he he'.le hp hf
  exact ⟨_,_,_,_,hρ,hclose⟩

end CentralTargetRates
