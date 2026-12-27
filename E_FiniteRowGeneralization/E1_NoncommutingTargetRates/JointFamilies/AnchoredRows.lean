import RepeatedOutput

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {X : ι → Sq I} {Y : ι → Sq J}

def resetRows (Y : ι → Sq J) (j : ι) (t : ℝ) (i : ι) := t • Y i + (1-t) • Y j

omit [Fintype J] [DecidableEq J] in
theorem reset_rows_anchor (Y : ι → Sq J) (j : ι) (t : ℝ) : resetRows Y j t j = Y j := by
  rw [resetRows,← add_smul,add_sub_cancel,one_smul]

omit [Fintype J] [DecidableEq J] in
theorem reset_rows_limit (Y : ι → Sq J) (j : ι) :
    Tendsto (resetRows Y j) (𝓝[<] 1) (𝓝 Y) := by
  have h : Continuous (resetRows Y j) := by
    apply continuous_pi
    intro i
    unfold resetRows
    fun_prop
  have he : resetRows Y j 1 = Y := by ext i : 1; simp [resetRows]
  simpa only [he] using (h.continuousWithinAt (s := Set.Iio (1:ℝ)) (x := 1)).tendsto

omit [DecidableEq J] in
theorem reset_rows_faithful (hy : ∀ i, IsFaithfulState (Y i)) (j : ι)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : ι) : IsFaithfulState (resetRows Y j t i) := by
  exact ⟨((hy i).1.smul ht.1).add_posSemidef
    ((hy j).1.posSemidef.smul (sub_nonneg.mpr ht.2.le)),
    (mixture_state (hy i).isQuantumState (hy j).isQuantumState ht).2⟩

theorem threshold_reset [Fintype ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (j : ι) (p : AtLeastOne X Y)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : StrictGain X (resetRows Y j t) := by
  let : Nonempty ι := ⟨j⟩
  have q i := (hy i).isQuantumState
  obtain ⟨n,hn,e⟩ := faithful_mixture_growth q (hy j) ht
  exact gain_compose hx q (fun i => (reset_rows_faithful hy j ht i).isQuantumState)
    p ⟨n,n+1,hn,Nat.lt_succ_self _,e⟩

theorem threshold_near [Fintype ι] [Nonempty ι] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (h : ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ FixedOverhead X Z) :
    AtLeastOne X Y := by
  let S : Set (ι → Sq J) := {Z | (∀ i, IsQuantumState (Z i)) ∧ FixedOverhead X Z}
  have : (𝓝[S] Y).NeBot := frequently_iff_neBot.mp h
  have hs : ∀ᶠ Z in 𝓝[S] Y, Z ∈ S := self_mem_nhdsWithin
  exact overhead_limit (Z := id) hx hy (hs.mono fun _ h => h.1)
    (fun i => ((continuous_apply i).continuousWithinAt (s := S) (x := Y)).tendsto)
    (hs.mono fun _ h => h.2)

theorem threshold_iff_reset [Fintype ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (j : ι) : AtLeastOne X Y ↔
    ∀ t ∈ Set.Ioo (0:ℝ) 1, StrictGain X (resetRows Y j t) := by
  let : Nonempty ι := ⟨j⟩
  refine ⟨fun p _ => threshold_reset hx hy j p,fun p => threshold_near hx hy ?_⟩
  apply (reset_rows_limit Y j).frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨n,m,hn,hm,g⟩ := p t ht
  have hz i := (reset_rows_faithful hy j ht i).isQuantumState
  exact ⟨hz,overhead_of_equal hz (eventual_equal_of_gain hx hz hn hm g)⟩

section Finite
variable {h a b : ℕ} {U : Fin h → Sq (Fin a)} {V : Fin h → Sq (Fin b)}

theorem simultaneous_reset (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (U i)) (hy : ∀ i, IsFaithfulState (V i))
    (j : Fin h) (p : AtLeastOne U V) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (∀ᶠ n in atTop, plainBlocks U (resetRows V j t) n n) ∧ FaithfulReturn U (resetRows V j t) := by
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨n,m,hn,hm,g⟩ := threshold_reset (fun i => (hx i).isQuantumState) hy j p ht
  exact faithful_return_of_gain ha hb hx (reset_rows_faithful hy j ht) hn hm g

theorem simultaneous_near (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (U i)) (hy : ∀ i, IsFaithfulState (V i))
    (j : Fin h) (p : AtLeastOne U V) :
    ∃ᶠ Z in 𝓝 V, (∀ i, IsQuantumState (Z i)) ∧ Z j = V j ∧
      (∀ᶠ n in atTop, plainBlocks U Z n n) ∧ FaithfulReturn U Z := by
  apply (reset_rows_limit V j).frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  exact ⟨fun i => (reset_rows_faithful hy j ht i).isQuantumState,reset_rows_anchor _ _ _,
    simultaneous_reset ha hb hx hy j p ht⟩

end Finite
end QuantumCommon
