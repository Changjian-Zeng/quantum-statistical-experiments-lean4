import LayerGain
import LayerTransfer

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V U : ι → Sq J} {τ : Sq J} {j : ι}

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem row_line_tendsto (X : ι → Sq I) (j : ι) (V : ι → Sq J) (τ : Sq J)
    {D : Type} {l : Filter D} {a u : D → ℝ} (ha : Tendsto a l (𝓝 0))
    {v : ℝ} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun x => rowLine X j V τ (a x) (u x)) l (𝓝 V) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have c : Continuous (fun x : ℝ × ℝ => rowLine X j V τ x.1 x.2 i) := by
    unfold rowLine layerRow outerLetter
    split <;> fun_prop
  have e := (c.tendsto (0,v)).comp (ha.prodMk_nhds hu)
  simpa only [Function.comp_def,rowLine,sub_zero,one_smul,zero_smul,add_zero] using e

theorem layer_neighborhood [Fintype ι] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hτ : IsFaithfulState τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ι → Sq J, ((∀ i, IsQuantumState (U i)) ∧ U j = Y j ∧ LocalRepair X Y j U) ∧
      ∀ i, halfTrace (U i - Y i) < ε := by
  by_cases f : ApproachedByBlocks X Y j
  · obtain ⟨t,_,p⟩ := layer_transfer hx hy f
    obtain ⟨V,hv,he,d,n,hn,g⟩ := layer_gain hy hτ j hε
    let l := n*(t+1)
    let k := l+t+1
    have hl : 0 < l := Nat.mul_pos hn (Nat.succ_pos _)
    have hk : 0 < k := Nat.succ_pos _
    have g' : plainBlocks Y V l k := by
      have e := repeat_block (plain_stable Y V (fun i => (hy i).2) (fun i => (hv i).2)) g (t+1)
      rwa [show (n+1)*(t+1) = k by unfold k l; ring] at e
    have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
    obtain ⟨u,h0,h1⟩ := exists_between (show (0:ℝ) < min 1 (1/2/(k:ℝ)) by positivity)
    obtain ⟨h1,h2⟩ := lt_min_iff.mp h1
    have hu : u ∈ Set.Ioo (0:ℝ) 1 := ⟨h0,h1⟩
    have hz : (k:ℝ)*u ≤ 1/2 := by rw [mul_comm]; exact ((lt_div_iff₀ pos).mp h2).le
    have near (i : ι) : ∀ᶠ a in 𝓝[>] (0:ℝ), halfTrace (rowLine X j V τ a u i - Y i) < ε := by
      have b := row_line_tendsto X j V τ (tendsto_id.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))) (tendsto_const_nhds (x := u))
      have c : Continuous (fun Z : ι → Sq J => halfTrace (Z i - Y i)) :=
        continuous_halfTrace.comp ((continuous_apply i).sub continuous_const)
      exact ((c.tendsto V).comp b).eventually (gt_mem_nhds (d i))
    obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioo (0:ℝ) 1 from
      Ioo_mem_nhdsGT zero_lt_one).and (eventually_all.mpr near)).exists
    exact ⟨_,⟨row_line_state X j hv hτ ha hu,(row_line_anchor X j V τ a u).trans he,
      l,t,hl,p hv he hτ hl hk g' ha hu hz⟩,ha'⟩
  unfold ApproachedByBlocks at f
  rw [trace_neighborhood] at f
  push Not at f
  obtain ⟨δ,hδ,b⟩ := f
  refine ⟨Y,⟨hy,rfl,1,1,by decide,δ,hδ,?_⟩,fun i => by simpa [halfTrace] using hε⟩
  intro Z hz hj d g
  obtain ⟨i,hi⟩ := b Z ⟨hz,hj,g⟩
  exact False.elim ((d i).not_ge hi)

end QuantumCommon
