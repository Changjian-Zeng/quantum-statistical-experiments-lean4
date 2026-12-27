import SpcConstruct

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open Filter Topology CatalystCenterPetz
open scoped ENNReal
variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

omit [DecidableEq I] in
theorem fixed_range (S : Submodule ℂ (I → ℂ)) (Z : Sq I) (h : Ortho S * Z = Z) :
    LinearMap.range Z.mulVecLin ≤ S := by
  have hr := (ortho_spec S).2.2
  exact le_trans (b := LinearMap.range (Ortho S).mulVecLin)
    (by rw [← h,Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _) hr.le

theorem side_stock (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : 0 < asymptoticRateOf (plainBlocks X Y)) :
    ∃ b : ℕ, 0 < b ∧ ∀ t : ℕ, plainBlocks X Y (b*t) t := by
  let S := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  obtain ⟨b,hb,hb'⟩ := (positive_iff_one S).mp h
  refine ⟨b,hb,?_⟩
  intro t
  induction t with
  | zero => exact S.empty _
  | succ t ih =>
    rw [Nat.mul_succ]
    exact S.add ih hb'

variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem support_completion (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hpos : 0 < asymptoticRateOf (plainBlocks X Y))
    {σ : Sq D} (hσ : IsFaithfulState σ) {r δ : ℝ} (hr : 0 < r)
    (hf : ENNReal.ofReal r < freeRate X Y) (hd : 0 < δ) (L : ℝ) :
    ∃ b : ℕ, 0 < b ∧ plainBlocks X Y b 1 ∧
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let m := ⌊r*n⌋₊
      let l := ⌊δ*m⌋₊
      let Z := mixedRows Y σ (1-e)
      ∃ Φ : CPTPMap (Fin (b * (2*Fintype.card T) + n) → I) (Fin m → D),
      ∀ i, let Ω := Φ.apply (tensorPowerMat (X i) (b * (2*Fintype.card T) + n))
           let P := Ortho (LinearMap.range (Y i).mulVecLin)
           RareProj P m l * Ω = Ω ∧ LinearMap.range Ω.mulVecLin ≤ rareSpace P m l ∧
           SplitCost (Ω - tensorPowerMat (Z i) m) (Real.exp (-L*m)) ∧
           2 * halfTrace (Ω - tensorPowerMat (Z i) m) ≤ Real.exp (-L*m) := by
  obtain ⟨b,hb,stock⟩ := side_stock hx hy hpos
  let P (i : T) := Ortho (LinearMap.range (Y i).mulVecLin)
  have hp (i : T) : P i * P i = P i := (ortho_spec _).2.1
  have hw := repair_stage hx hy P hp (fun i => range_fix (Y i)) σ hr hd L
  refine ⟨b,hb,by simpa using stock 1,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),hw] with e he he' hstage
  have he0 : 0 < e := he
  have hmix : 1-e ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he',sub_lt_self _ he0⟩
  filter_upwards [noisy_blocks hx hy hσ hr.le hf ⟨1-e,hmix⟩,hstage] with n hn hstep
  let m := ⌊r*n⌋₊
  let a := 2*Fintype.card T
  obtain ⟨G,hG⟩ := hstep hn
  have hu : Exact (fun i => tensorPowerMat (X i) (b*a+n))
      (fun i => G.apply (Tens a (Y i) ⊗ₖ Tens n (X i))) :=
    exact_trans (trim_parallel (stock a) (exact_id _)) ⟨G,fun _ => rfl⟩
  obtain ⟨Φ,hΦ⟩ := hu
  dsimp only
  refine ⟨Φ,?_⟩
  intro i
  rw [hΦ i]
  obtain ⟨hs,ht⟩ := hG i
  refine ⟨hs,?_,ht,split_trace_bound ht⟩
  let S := rareSpace (P i) m ⌊δ*m⌋₊
  exact fixed_range S _ hs

end SupportCompletion
