import LayerWitness
import LayerLimit
import LayerSlope

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V U : ι → Sq J} {τ : Sq J} {j : ι}

/-- The upper estimate applies to every anchored path. -/
theorem anchored_path_upper [Fintype ι] (X : ι → Sq I) {D : Type} {l : Filter D}
    {W : D → ι → Sq J} (lim : Tendsto W l (𝓝 Y))
    (h : ∀ᶠ x in l, (∀ i, IsQuantumState (W x i)) ∧ W x j = Y j)
    {b : ℝ≥0∞} (hb : anchorRate X Y j < b) :
    ∀ᶠ x in l, asymptoticRateOf (plainBlocks X (W x)) < b := by
  obtain ⟨ε,d⟩ := iInf_lt_iff.mp hb
  have near (i : ι) : ∀ᶠ x in l, halfTrace (W x i - Y i) < ε.val := by
    have c : Continuous (fun Z : ι → Sq J => halfTrace (Z i - Y i)) :=
      continuous_halfTrace.comp ((continuous_apply i).sub continuous_const)
    have e : halfTrace (Y i - Y i) < ε.val := by simp [halfTrace]; exact ε.2
    exact ((c.tendsto Y).comp lim).eventually (gt_mem_nhds e)
  filter_upwards [h,eventually_all.mpr near] with x hx he
  exact (le_iSup _ ⟨W x,hx,he⟩).trans_lt d

/-- Either parameter can approach zero at an arbitrary speed. -/
theorem layer_rate_limit [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : ι) (hτ : IsFaithfulState τ)
    {D : Type} {l : Filter D} {a u : D → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hu : Tendsto u l (𝓝[>] 0)) :
    Tendsto (fun x => asymptoticRateOf (plainBlocks X (rowLine X j Y τ (a x) (u x))))
      l (𝓝 (anchorRate X Y j)) := by
  let _ := line_dimension (hy j)
  have ha' := ha.eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
  have hu' := hu.eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
  have lim := row_line_tendsto X j Y τ (ha.mono_right nhdsWithin_le_nhds)
    (hu.mono_right nhdsWithin_le_nhds)
  apply layer_limit
  · intro b hb
    apply anchored_path_upper X lim _ hb
    filter_upwards [ha',hu'] with x h1 h2
    exact ⟨row_line_state X j hy hτ h1 h2,row_line_anchor X j Y τ _ _⟩
  intro hL
  obtain ⟨t,_,p⟩ := layer_transfer hx hy (anchor_approach hx hL)
  refine ⟨t,?_⟩
  intro k hk r hr h
  have small : ∀ᶠ x in l, (k:ℝ)*u x ≤ 1/2 := by
    have f := (hu.mono_right nhdsWithin_le_nhds).const_mul (k:ℝ)
    exact (f.eventually (gt_mem_nhds (show (k:ℝ)*0 < 1/2 by norm_num))).mono
      fun _ hl => hl.le
  filter_upwards [ha',hu',small] with x h1 h2 h3
  have g : plainBlocks Y Y k k := exact_id _
  exact layer_slope_bound hx (row_line_state X j hy hτ h1 h2) hk hr h
    (p hy rfl hτ hk hk g h1 h2 h3)

/-- In particular the same scalar can be used for both target mixtures. -/
theorem layer_rate_diagonal [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : ι) (hτ : IsFaithfulState τ) :
    Tendsto (fun a => asymptoticRateOf (plainBlocks X (rowLine X j Y τ a a)))
      (𝓝[>] (0:ℝ)) (𝓝 (anchorRate X Y j)) :=
  layer_rate_limit hx hy j hτ tendsto_id tendsto_id

end QuantumCommon
