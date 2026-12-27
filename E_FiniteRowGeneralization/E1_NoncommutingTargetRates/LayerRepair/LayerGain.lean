import GrowthSeed
import ReserveGrowth
import LayerConstant

/-! A strict gain into arbitrarily close target rows fixing a designated anchor.
Only the construction on distinct states needs an injective row map. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology

variable {ι J : Type} [Fintype J] [DecidableEq J]

private theorem layer_gain_parameter {n : ℕ} (hn : 0 < n) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1, (n:ℝ)*u ≤ 1/2 := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨u,hu,lt⟩ := exists_between (show (0:ℝ) < min 1 (1/2/(n:ℝ)) by positivity)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp lt
  exact ⟨u,⟨hu,ha⟩,by rw [mul_comm]; exact ((lt_div_iff₀ p).mp hb).le⟩

private theorem layer_gain_near [Fintype ι] (Z B : ι → Sq J) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, ∀ i, halfTrace ((1-a) • Z i + a • B i - Z i) < ε := by
  have near (i : ι) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      halfTrace ((1-a) • Z i + a • B i - Z i) < ε := by
    let f (a : ℝ) := (1-a) • Z i + a • B i - Z i
    have hc : Continuous f := by unfold f; fun_prop
    have h : halfTrace (f 0) < ε := by simpa [f,halfTrace] using hε
    exact (continuous_halfTrace.comp hc).continuousWithinAt.eventually (gt_mem_nhds h)
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (ha.and (eventually_all.mpr near)).exists

/-- A single common channel converts a positive number of copies into one
more copy. The same output and channel are reused on each repeated row. -/
theorem layer_gain [Fintype ι] [Nonempty J] {Y : ι → Sq J} {τ : Sq J}
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (j : ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ι → Sq J, (∀ i, IsQuantumState (V i)) ∧ V j = Y j ∧
      (∀ i, halfTrace (V i - Y i) < ε) ∧
      ∃ n : ℕ, 0 < n ∧ plainBlocks Y V n (n+1) := by
  classical
  let Z : Set.range Y → Sq J := fun z => z.val
  let f (i : ι) : Set.range Y := ⟨Y i,Set.mem_range_self i⟩
  let k := f j
  have hy' (z : Set.range Y) : IsQuantumState (Z z) := by
    obtain ⟨_,i,rfl⟩ := z
    exact hy i
  have hi : Function.Injective Z := fun _ _ h => Subtype.ext h
  obtain ⟨t,ht,p⟩ := layer_preparation hy' hi k
  have h2 : 0 < 2*t := by omega
  obtain ⟨u,hu,hz⟩ := layer_gain_parameter h2
  let B := layerRow Z k (Z k) (outerLetter (Z k) τ u)
  have hb : ∀ z, IsQuantumState (B z) := layer_state Z k (hy' k) hτ hu
  have hk : B k = Z k := layer_inner _ _ (X := Z) (j := k) (i := k) le_rfl
  obtain ⟨a,ha,near⟩ := layer_gain_near Z B hε
  have full := layer_power p (hy' k) hτ hu h2 hz
  obtain ⟨x,hx,seed⟩ := growth_seed hy' hτ k p ht ha hu hz
  obtain ⟨n,hn,F,out⟩ := reserve_growth hy' hb ht ha full hx seed
  let V (z : Set.range Y) := (1-a) • Z z + a • B z
  have hv (z : Set.range Y) : IsQuantumState (V z) := by
    unfold V
    rw [add_comm]
    exact mixture_state (hb z) (hy' z) ha
  have fixed : V k = Z k := by
    unfold V
    rw [hk,← add_smul,sub_add_cancel,one_smul]
  exact ⟨fun i => V (f i),fun i => hv (f i),fixed,fun i => near (f i),
    n,hn,F,fun i => out (f i)⟩

end QuantumCommon
