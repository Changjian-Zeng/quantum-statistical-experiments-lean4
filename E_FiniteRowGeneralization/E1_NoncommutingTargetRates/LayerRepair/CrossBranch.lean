import LayerConstant
import MixtureBranch

/-! Transfer across distinct input and output spaces with a fixed preparation source. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {ι D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : ι → Sq D} {X : ι → Sq I} {V : ι → Sq J} {τ : Sq J} {j : ι}

private def crossRows (W : ι → Sq D) (X : ι → Sq I) (j : ι) : Set (ι → Sq I) :=
  {Z | (∀ i, IsQuantumState (Z i)) ∧ Z j = X j ∧
    ∀ i, InsideRow W j i → InsideRow Z j i}

omit [DecidableEq D] in
private theorem cross_local [Fintype ι]
    {P : (ι → Sq I) → Prop} (h : ∀ᶠ Z in 𝓝[crossRows W X j] X, P Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq I, (∀ i, IsQuantumState (Z i)) → Z j = X j →
      (∀ i, halfTrace (Z i - X i) < δ) →
      (∀ i, InsideRow W j i → InsideRow Z j i) → P Z := by
  have hn : ¬ (∃ᶠ Z in 𝓝 X, Z ∈ crossRows W X j ∧ ¬ P Z) := by
    intro f
    obtain ⟨Z,⟨hz,ne⟩,g⟩ := (f.and_eventually (eventually_nhdsWithin_iff.mp h)).exists
    exact ne (g hz)
  rw [trace_neighborhood] at hn
  push Not at hn
  obtain ⟨δ,hδ,hd⟩ := hn
  refine ⟨δ,hδ,?_⟩
  intro Z hz hj d hr
  have s : Z ∈ crossRows W X j := ⟨hz,hj,hr⟩
  by_contra bad
  obtain ⟨i,hi⟩ := hd Z ⟨s,bad⟩
  exact (d i).not_ge hi

omit [Fintype J] [DecidableEq J] in
private theorem cross_balance (A T : Sq J) {c : ℝ} (hc : c ≠ 0) :
    (1-c) • A + c • (c⁻¹ • T + (1-c⁻¹) • A) = T := by
  rw [smul_add,smul_inv_smul₀ hc,smul_smul,mul_sub,mul_inv_cancel₀ hc,mul_one]
  module

omit [Fintype J] [DecidableEq J] in
private theorem cross_center (A B T : Sq J) {c : ℝ} (hc : c ≠ 0)
    (h : (1-c) • A + c • B = T) :
    c⁻¹ • T + (1-c⁻¹) • A = B := by
  have e := add_left_cancel ((cross_balance A T hc).trans h.symm)
  simpa only [inv_smul_smul₀ hc] using congrArg (fun R => c⁻¹ • R) e

omit [Fintype J] [DecidableEq J] in
private theorem cross_anchor (A B : Sq J) {c : ℝ} (hc : c < 1)
    (h : (1-c) • A + c • B = B) : A = B := by
  have e : (1-c) • A = (1-c) • B := by
    apply add_right_cancel (b := c • B)
    rw [h, ← add_smul, sub_add_cancel, one_smul]
  simpa only [inv_smul_smul₀ (sub_pos.mpr hc).ne'] using
    congrArg (fun R => (1-c)⁻¹ • R) e

omit [DecidableEq I] [DecidableEq J] in
private theorem cross_product_state {A : Sq J} {B : Sq I}
    (ha : IsQuantumState A) (hb : IsQuantumState B) : IsQuantumState (A ⊗ₖ B) :=
  ⟨ha.1.kronecker hb.1, by rw [trace_kronecker,ha.2,hb.2,mul_one]⟩

/-- Keep the non-total-replacement branch fixed. Only the all-replacement
preparation changes with the nearby target. -/
theorem cross_branch [Fintype ι] [Nonempty J] (hw : ∀ i, IsQuantumState (W i))
    (hx : ∀ i, IsQuantumState (X i)) (hv : ∀ i, IsQuantumState (V i)) (j : ι)
    (hs : ∀ i, InsideRow W j i → InsideRow X j i)
    (hτ : IsFaithfulState τ) {l t k : ℕ} (_hl : 0 < l) (hk : 0 < k)
    (p : LayerPreparation W j t) (g : plainBlocks X V l k) {a u : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hz : (k:ℝ)*u ≤ 1/2) :
    let B := layerRow W j (V j) (outerLetter (V j) τ u)
    let U := fun i => (1-a) • V i + a • B i
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq I, (∀ i, IsQuantumState (Z i)) → Z j = X j →
      (∀ i, halfTrace (Z i - X i) < δ) →
      (∀ i, InsideRow W j i → InsideRow Z j i) →
      Exact (fun i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (W i) t)
        (fun i => tensorPowerMat (U i) k) := by
  let c := a^k
  have hc : 0 < c := pow_pos ha.1 _
  have h1 : c < 1 := pow_lt_one₀ ha.1.le ha.2 hk.ne'
  let B := layerRow W j (V j) (outerLetter (V j) τ u)
  let U := fun i => (1-a) • V i + a • B i
  have hb : ∀ i, IsQuantumState (B i) := layer_state W j (hv j) hτ hu
  have bu (i) (hi : InsideRow W j i) : B i = V j := layer_inner _ _ hi
  have bj : B j = V j := bu _ le_rfl
  have uj : U j = V j := by
    rw [show U j = (1-a) • V j + a • B j from rfl,bj,← add_smul,sub_add_cancel,one_smul]
  have hu' (i) : IsQuantumState (U i) := by
    unfold U
    rw [add_comm]
    exact mixture_state (hb i) (hv i) ha
  have ur (i) (hi : InsideRow W j i) :
      LinearMap.range (U i).mulVecLin ≤ LinearMap.range (V j).mulVecLin := by
    have h := layer_block_range hx hv hk g (hs i hi)
    unfold U
    rw [bu _ hi]
    exact layer_range_linear h le_rfl _ _
  let R := fun (Z : ι → Sq I) i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (W i) t
  have wp (Z : ι → Sq I) (h : ∀ i, IsQuantumState (Z i)) (i) : IsQuantumState (R Z i) :=
    cross_product_state (tensorPowerMat_isQuantumState (h i) l)
      (tensorPowerMat_isQuantumState (hw i) t)
  obtain ⟨Ψ,e⟩ := mixture_branch hv hb ha hk
  have bp : plainBlocks W B t k := layer_power p (hv j) hτ hu hk hz
  obtain ⟨Φ,f⟩ := exact_trans (exact_kron g bp)
    (show Exact (fun i => tensorPowerMat (V i) k ⊗ₖ tensorPowerMat (B i) k)
      (fun i => Ψ.apply (tensorPowerMat (V i) k ⊗ₖ tensorPowerMat (B i) k)) from
      ⟨Ψ,fun _ => rfl⟩)
  let F := fun Z i => Φ.apply (R Z i)
  have eq (i) : (1-c) • F X i + c • tensorPowerMat (B i) k = tensorPowerMat (U i) k := by
    unfold F R
    rw [f]
    exact e i
  have fj : F X j = tensorPowerMat (V j) k := by
    have h := eq j
    rw [bj,uj] at h
    exact cross_anchor _ _ h1 h
  let T := fun Z i => c⁻¹ • tensorPowerMat (U i) k + (1-c⁻¹) • F Z i
  have center : ∀ᶠ Z in 𝓝[crossRows W X j] X,
      NearCenter W j (tensorPowerMat (V j) k) (T Z) := by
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
        layer_exact_range (wp Z hZ') (show Exact (R Z) (F Z) from ⟨Φ,fun _ => rfl⟩)
          (layer_range_kron (tensor_range_mono (hr i hi) l) (tensor_range_mono hi t))
      have z : F Z j = F X j := by simp only [F,R,hj]
      rw [z,fj] at fr
      exact layer_range_linear (tensor_range_mono (ur i hi) k) fr _ _
  have limit (i) : Tendsto (fun Z => T Z i) (𝓝[crossRows W X j] X)
      (𝓝 (tensorPowerMat (B i) k)) := by
    have cw : Continuous (fun Z => R Z i) := by
      apply continuous_matrix
      intro x y
      simp only [R,kroneckerMap_apply,tensorPowerMat_apply]
      fun_prop
    have cf : Continuous (fun Z => F Z i) := Φ.toLinearMap.continuous_of_finiteDimensional.comp cw
    have ct : Continuous (fun Z => T Z i) := by
      unfold T
      exact continuous_const.add (cf.const_smul (1-c⁻¹))
    have ty : T X i = tensorPowerMat (B i) k := cross_center _ _ _ hc.ne' (eq i)
    rw [← ty]
    exact (ct.tendsto X).mono_left nhdsWithin_le_nhds
  have dec := layer_power_near p (hv j) hτ hu hk hz T center limit
  apply cross_local (W := W) (X := X) (j := j) (P := fun Z =>
    Exact (R Z) (fun i => tensorPowerMat (U i) k))
  filter_upwards [dec,self_mem_nhdsWithin] with Z hdec hZ
  have drop : Exact (R Z) (fun i => tensorPowerMat (W i) t) :=
    mean_drop_left _ _ (fun i => (tensorPowerMat_isQuantumState (hZ.1 i) l).2)
  obtain ⟨Λ,hR⟩ := exact_trans drop hdec
  obtain ⟨G,hG⟩ := RowEmission.combine Φ Λ (sub_nonneg.mpr h1.le) hc.le (sub_add_cancel 1 c)
  refine ⟨G, fun i => ?_⟩
  change G.apply (R Z i) = tensorPowerMat (U i) k
  rw [hG,hR]
  exact cross_balance (F Z i) _ hc.ne'

end QuantumCommon
