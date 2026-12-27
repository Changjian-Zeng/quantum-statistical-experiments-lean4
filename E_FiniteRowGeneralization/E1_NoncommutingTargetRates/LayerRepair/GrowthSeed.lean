import LayerPreparation
import LayerRange

/-! A positive contribution from the mixed word while retaining the reserve
of replacement copies. Both words are prepared by one fixed input block. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {ι J : Type} [Fintype J] [DecidableEq J]

private theorem growth_product {A B : Sq J} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (r s : ℕ) : IsQuantumState (tensorPowerMat A r ⊗ₖ tensorPowerMat B s) :=
  ⟨(tensorPowerMat_posSemidef ha.1 r).kronecker (tensorPowerMat_posSemidef hb.1 s),
    by rw [trace_kronecker,tensorPowerMat_trace,tensorPowerMat_trace,ha.2,hb.2,
      one_pow,one_pow,one_mul]⟩

private theorem growth_center {σ τ : Sq J} {u : ℝ} (hs : IsQuantumState σ)
    (ht : IsFaithfulState τ) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (r s : ℕ) (hn : 0 < r+s) (hz : ((r+s:ℕ):ℝ)*u ≤ 1/2) :
    let V := outerLetter σ τ u
    IsFaithfulState ((2:ℝ) • (tensorPowerMat V r ⊗ₖ tensorPowerMat V s) -
      (tensorPowerMat σ r ⊗ₖ tensorPowerMat σ s)) := by
  intro V
  have hv := (outer_state hs ht hu).isQuantumState
  constructor
  · have h := flag_center_positive hs ht hu hn hz
    rw [tensor_split _ r s,tensor_split _ r s] at h
    have he := h.submatrix (splitWord J r s).symm.injective
    simpa only [submatrix_sub,submatrix_smul,Pi.sub_apply,Pi.smul_apply,
      submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using he
  · rw [trace_sub,trace_smul,(growth_product hv hv r s).2,(growth_product hs hs r s).2,
      Complex.real_smul]
    norm_num

private theorem growth_rescale {K L : Type} (W D : Sq K) (R : Sq L)
    {g c w : ℝ} (eq : c * (1-g+g*w) = w) :
    c • (g • (W ⊗ₖ R) + (1-g) • (D ⊗ₖ R)) =
      (w • D + (g*c) • (W - w • D)) ⊗ₖ R := by
  have e : c * (1-g) = w - g*c*w := by linarith
  rw [← smul_kronecker,← smul_kronecker,← add_kronecker,← smul_kronecker]
  apply congrArg (fun M : Sq K => M ⊗ₖ R)
  rw [smul_add,smul_smul,smul_smul,e]
  module

/-- Together the first word and its reserve contain exactly twice the number
of input copies. A single common multiplier converts a small convex mixture
to the unnormalized output needed for concatenation. -/
theorem growth_seed [Nonempty J] {Y : ι → Sq J} {τ : Sq J} {t : ℕ}
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (j : ι)
    (p : LayerPreparation Y j t) (ht : 0 < t) {a u : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hz : ((2*t:ℕ):ℝ)*u ≤ 1/2) :
    let B := layerRow Y j (Y j) (outerLetter (Y j) τ u)
    ∃ x : ℝ, 0 < x ∧ RowEmission Y t (fun i =>
      (a^(t+1) • tensorPowerMat (B i) (t+1) + x •
        (tensorPowerMat ((1-a) • Y i + a • B i) (t+1) -
          a^(t+1) • tensorPowerMat (B i) (t+1))) ⊗ₖ tensorPowerMat (B i) (t-1)) := by
  intro B
  let r := t+1
  let s := t-1
  let U := outerLetter (Y j) τ u
  let V (i : ι) := (1-a) • Y i + a • B i
  let M (A : Sq J) := tensorPowerMat A r ⊗ₖ tensorPowerMat A s
  let W (i : ι) := tensorPowerMat (V i) r ⊗ₖ tensorPowerMat (B i) s
  let T (g : ℝ) (i : ι) := g • W i + (1-g) • M (B i)
  have hb (i : ι) : IsQuantumState (B i) := by
    unfold B layerRow
    split
    · exact hy j
    · exact (outer_state (hy j) hτ hu).isQuantumState
  have hv (i : ι) : IsQuantumState (V i) := by
    unfold V
    rw [add_comm]
    exact mixture_state (hb i) (hy i) ha
  have hg : ∀ᶠ g in 𝓝[>] (0:ℝ), g ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have near : ∀ᶠ g in 𝓝[>] (0:ℝ), NearCenter Y j (M (Y j)) (T g) := by
    filter_upwards [hg] with g h i
    have z := mixture_state (growth_product (hv i) (hb i) r s)
      (growth_product (hb i) (hb i) r s) h
    refine ⟨z.1.isHermitian,z.2,?_⟩
    intro hi
    have e : B i = Y j := by simp [B,layerRow,hi]
    have v : LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
      unfold V
      rw [e]
      exact layer_range_linear hi le_rfl _ _
    have w : LinearMap.range (W i).mulVecLin ≤ LinearMap.range (M (Y j)).mulVecLin := by
      unfold W
      rw [e]
      exact layer_range_kron (tensor_range_mono v r) le_rfl
    unfold T
    rw [e]
    exact layer_range_linear w le_rfl _ _
  have lim (i : ι) : Tendsto (fun g => T g i) (𝓝[>] 0)
      (𝓝 (layerRow Y j (M (Y j)) (M U) i)) := by
    have e : layerRow Y j (M (Y j)) (M U) i = M (B i) := by
      by_cases hi : InsideRow Y j i
      · have h : B i = Y j := by simp [B,layerRow,hi]
        rw [h]
        simp [layerRow,hi]
      · have h : B i = U := by simp [B,layerRow,hi,U]
        rw [h]
        simp [layerRow,hi]
    rw [e]
    exact blend_limit (W i) (M (B i))
  have size : r+s = 2*t := by unfold r s; omega
  have center := growth_center (hy j) hτ hu r s (by omega) (by rwa [size])
  have prep := p (M (Y j)) (M U) (growth_product (hy j) (hy j) r s) center T near lim
  obtain ⟨g,pg,step⟩ := (hg.and prep).exists
  let w := a^r
  let c := w / (1-g+g*w)
  have hw : 0 < w := pow_pos ha.1 r
  have hd := add_pos (sub_pos.mpr pg.2) (mul_pos pg.1 hw)
  have hc : 0 < c := div_pos hw hd
  refine ⟨g*c,mul_pos pg.1 hc,((RowEmission.of_exact step).scale hc.le).congr ?_⟩
  intro i
  exact growth_rescale _ _ _ (g := g) (c := c) (w := w) (div_mul_cancel₀ w hd.ne')

end QuantumCommon
