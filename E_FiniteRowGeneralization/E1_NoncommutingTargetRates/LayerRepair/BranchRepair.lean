import LayerConstant
import MixtureBranch

/-! A fixed complementary branch and a variable preparation branch repair
the full product target throughout a neighborhood of the original rows. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V : ι → Sq J} {τ : Sq J} {j : ι}

private def branchRows (X : ι → Sq I) (Y : ι → Sq J) (j : ι) : Set (ι → Sq J) :=
  {Z | (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧
    ∀ i, InsideRow X j i → InsideRow Z j i}

private theorem branch_local [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    {P : (ι → Sq J) → Prop} (h : ∀ᶠ Z in 𝓝[branchRows X Y j] Y, P Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
      (∀ i, halfTrace (Z i - Y i) < δ) →
      (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) → P Z := by
  have hn : ¬ (∃ᶠ Z in 𝓝 Y, Z ∈ branchRows X Y j ∧ ¬ P Z) := by
    intro f
    obtain ⟨Z,⟨hz,ne⟩,g⟩ := (f.and_eventually (eventually_nhdsWithin_iff.mp h)).exists
    exact ne (g hz)
  rw [trace_neighborhood] at hn
  push Not at hn
  obtain ⟨δ,hδ,hd⟩ := hn
  refine ⟨δ,hδ,?_⟩
  rintro Z hz hj d ⟨n,m,_,hm,g⟩
  have s : Z ∈ branchRows X Y j :=
    ⟨hz,hj,fun _ hi => layer_block_range hx hz hm g hi⟩
  by_contra bad
  obtain ⟨i,hi⟩ := hd Z ⟨s,bad⟩
  exact (d i).not_ge hi

omit [Fintype J] [DecidableEq J] in
private theorem branch_balance (A T : Sq J) {c : ℝ} (hc : c ≠ 0) :
    (1-c) • A + c • (c⁻¹ • T + (1-c⁻¹) • A) = T := by
  rw [smul_add,smul_inv_smul₀ hc,smul_smul,mul_sub,mul_inv_cancel₀ hc,mul_one]
  module

omit [Fintype J] [DecidableEq J] in
private theorem branch_center (A B T : Sq J) {c : ℝ} (hc : c ≠ 0)
    (h : (1-c) • A + c • B = T) :
    c⁻¹ • T + (1-c⁻¹) • A = B := by
  have e := add_left_cancel ((branch_balance A T hc).trans h.symm)
  simpa only [inv_smul_smul₀ hc] using congrArg (fun R => c⁻¹ • R) e

omit [Fintype J] [DecidableEq J] in
private theorem branch_anchor (A B : Sq J) {c : ℝ} (hc : c < 1)
    (h : (1-c) • A + c • B = B) : A = B := by
  have e : (1-c) • A = (1-c) • B := by
    apply add_right_cancel (b := c • B)
    rw [h, ← add_smul, sub_add_cancel, one_smul]
  simpa only [inv_smul_smul₀ (sub_pos.mpr hc).ne'] using
    congrArg (fun R => (1-c)⁻¹ • R) e

omit [DecidableEq I] [DecidableEq J] in
private theorem branch_product_state {A : Sq J} {B : Sq I}
    (ha : IsQuantumState A) (hb : IsQuantumState B) : IsQuantumState (A ⊗ₖ B) :=
  ⟨ha.1.kronecker hb.1, by rw [trace_kronecker,ha.2,hb.2,mul_one]⟩

/-- Keep the non-total-replacement branch fixed. Only the all-replacement
preparation changes with the nearby target. -/
theorem branch_transfer [Fintype ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hv : ∀ i, IsQuantumState (V i)) (j : ι)
    (hs : ∀ i, InsideRow X j i → InsideRow Y j i) (he : V j = Y j)
    (hτ : IsFaithfulState τ) {l t k : ℕ} (_hl : 0 < l) (hk : 0 < k)
    (p : LayerPreparation X j t) (g : plainBlocks Y V l k) {a u : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hz : (k:ℝ)*u ≤ 1/2) :
    let B := layerRow X j (Y j) (outerLetter (Y j) τ u)
    let U := fun i => (1-a) • V i + a • B i
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
      (∀ i, halfTrace (Z i - Y i) < δ) →
      (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) →
      Exact (fun i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (X i) t)
        (fun i => tensorPowerMat (U i) k) := by
  let c := a^k
  have hc : 0 < c := pow_pos ha.1 _
  have h1 : c < 1 := pow_lt_one₀ ha.1.le ha.2 hk.ne'
  let B := layerRow X j (Y j) (outerLetter (Y j) τ u)
  let U := fun i => (1-a) • V i + a • B i
  have hb : ∀ i, IsQuantumState (B i) := layer_state X j (hy j) hτ hu
  have bu (i) (hi : InsideRow X j i) : B i = Y j := layer_inner _ _ hi
  have bj : B j = Y j := bu _ le_rfl
  have uj : U j = Y j := by
    rw [show U j = (1-a) • V j + a • B j from rfl, he,bj,← add_smul,sub_add_cancel,one_smul]
  have hu' (i) : IsQuantumState (U i) := by
    unfold U
    rw [add_comm]
    exact mixture_state (hb i) (hv i) ha
  have ur (i) (hi : InsideRow X j i) :
      LinearMap.range (U i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
    have h := layer_block_range hy hv hk g (hs i hi)
    rw [he] at h
    unfold U
    rw [bu _ hi]
    exact layer_range_linear h le_rfl _ _
  let W := fun (Z : ι → Sq J) i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (X i) t
  have wp (Z : ι → Sq J) (h : ∀ i, IsQuantumState (Z i)) (i) : IsQuantumState (W Z i) :=
    branch_product_state (tensorPowerMat_isQuantumState (h i) l)
      (tensorPowerMat_isQuantumState (hx i) t)
  obtain ⟨Ψ,e⟩ := mixture_branch hv hb ha hk
  have bp : plainBlocks X B t k := layer_power p (hy j) hτ hu hk hz
  obtain ⟨Φ,f⟩ := exact_trans (exact_kron g bp)
    (show Exact (fun i => tensorPowerMat (V i) k ⊗ₖ tensorPowerMat (B i) k)
      (fun i => Ψ.apply (tensorPowerMat (V i) k ⊗ₖ tensorPowerMat (B i) k)) from
      ⟨Ψ,fun _ => rfl⟩)
  let F := fun Z i => Φ.apply (W Z i)
  have eq (i) : (1-c) • F Y i + c • tensorPowerMat (B i) k = tensorPowerMat (U i) k := by
    unfold F W
    rw [f]
    exact e i
  have fj : F Y j = tensorPowerMat (Y j) k := by
    have h := eq j
    rw [bj,uj] at h
    exact branch_anchor _ _ h1 h
  let T := fun Z i => c⁻¹ • tensorPowerMat (U i) k + (1-c⁻¹) • F Z i
  have center : ∀ᶠ Z in 𝓝[branchRows X Y j] Y,
      NearCenter X j (tensorPowerMat (Y j) k) (T Z) := by
    filter_upwards [self_mem_nhdsWithin] with Z hZ i
    obtain ⟨hZ',hj,hr⟩ := hZ
    have hF : IsQuantumState (F Z i) := Φ.apply_isQuantumState (wp Z hZ' i)
    have hU := tensorPowerMat_isQuantumState (hu' i) k
    refine ⟨?_,?_,fun hi => ?_⟩
    · exact (hU.1.isHermitian.smul (by simp [IsSelfAdjoint])).add
        (hF.1.isHermitian.smul (by simp [IsSelfAdjoint]))
    · unfold T
      rw [trace_add,trace_smul,trace_smul,hU.2,hF.2,← add_smul,add_sub_cancel,one_smul]
    · have fr : LinearMap.range (F Z i).mulVecLin ≤ LinearMap.range (F Z j).mulVecLin :=
        layer_exact_range (wp Z hZ') (show Exact (W Z) (F Z) from ⟨Φ,fun _ => rfl⟩)
          (layer_range_kron (tensor_range_mono (hr i hi) l) (tensor_range_mono hi t))
      have z : F Z j = F Y j := by simp only [F,W,hj]
      rw [z,fj] at fr
      exact layer_range_linear (tensor_range_mono (ur i hi) k) fr _ _
  have limit (i) : Tendsto (fun Z => T Z i) (𝓝[branchRows X Y j] Y)
      (𝓝 (tensorPowerMat (B i) k)) := by
    have cw : Continuous (fun Z => W Z i) := by
      apply continuous_matrix
      intro x y
      simp only [W,kroneckerMap_apply,tensorPowerMat_apply]
      fun_prop
    have cf : Continuous (fun Z => F Z i) := Φ.toLinearMap.continuous_of_finiteDimensional.comp cw
    have ct : Continuous (fun Z => T Z i) := by
      unfold T
      exact continuous_const.add (cf.const_smul (1-c⁻¹))
    have ty : T Y i = tensorPowerMat (B i) k := branch_center _ _ _ hc.ne' (eq i)
    rw [← ty]
    exact (ct.tendsto Y).mono_left nhdsWithin_le_nhds
  have dec := layer_power_near p (hy j) hτ hu hk hz T center limit
  apply branch_local (Y := Y) (j := j) (P := fun Z =>
    Exact (W Z) (fun i => tensorPowerMat (U i) k)) hx
  filter_upwards [dec,self_mem_nhdsWithin] with Z hdec hZ
  have drop : Exact (W Z) (fun i => tensorPowerMat (X i) t) :=
    mean_drop_left _ _ (fun i => (tensorPowerMat_isQuantumState (hZ.1 i) l).2)
  obtain ⟨R,hR⟩ := exact_trans drop hdec
  obtain ⟨G,hG⟩ := RowEmission.combine Φ R (sub_nonneg.mpr h1.le) hc.le (sub_add_cancel 1 c)
  refine ⟨G, fun i => ?_⟩
  change G.apply (W Z i) = tensorPowerMat (U i) k
  rw [hG,hR]
  exact branch_balance (F Z i) _ hc.ne'

/-- Taking one more output than the combined input lengths gives local repair. -/
theorem branch_repair [Fintype ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hv : ∀ i, IsQuantumState (V i)) (j : ι)
    (hs : ∀ i, InsideRow X j i → InsideRow Y j i) (he : V j = Y j)
    (hτ : IsFaithfulState τ) {l t : ℕ} (hl : 0 < l) (p : LayerPreparation X j t)
    (g : plainBlocks Y V l (l+t+1)) {a u : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hz : ((l+t+1:ℕ):ℝ)*u ≤ 1/2) :
    let B := layerRow X j (Y j) (outerLetter (Y j) τ u)
    LocalRepair X Y j (fun i => (1-a) • V i + a • B i) :=
  ⟨l,t,hl,branch_transfer hx hy hv j hs he hτ hl (Nat.succ_pos _) p g ha hu hz⟩

end QuantumCommon
