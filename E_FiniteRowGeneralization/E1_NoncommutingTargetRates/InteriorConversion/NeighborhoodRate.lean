import InteriorRates
import TargetUpper

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I} {σ : Sq J}
    {P : (ι → Sq J) → Prop}

/-- First choose a single nearby experiment, then use its exact ordinary rate. -/
def neighborhoodRate (X : ι → Sq I) (Y : ι → Sq J) (P : (ι → Sq J) → Prop) : ℝ≥0∞ :=
  ⨅ ε : Set.Ioi (0:ℝ), ⨆ Z : {Z : ι → Sq J // ((∀ i, IsQuantumState (Z i)) ∧ P Z) ∧
    ∀ i, halfTrace (Z i - Y i) < ε.val}, asymptoticRateOf (plainBlocks X Z.val)

def freeRate (X : ι → Sq I) (Y : ι → Sq J) : ℝ≥0∞ :=
  neighborhoodRate X Y (fun _ => True)

def anchorRate (X : ι → Sq I) (Y : ι → Sq J) (j : ι) : ℝ≥0∞ :=
  neighborhoodRate X Y (fun Z => Z j = Y j)

theorem neighborhood_le_free (X : ι → Sq I) (Y : ι → Sq J) (P : (ι → Sq J) → Prop) :
    neighborhoodRate X Y P ≤ freeRate X Y := by
  apply iInf_mono
  intro ε
  apply iSup_le
  intro Z
  exact le_iSup_of_le ⟨Z.val,⟨Z.2.1.1,trivial⟩,Z.2.2⟩ le_rfl

variable [Fintype ι]

theorem near_slope_of_lt (hx : ∀ i, IsQuantumState (X i))
    {r : ℝ} (h : ENNReal.ofReal r < freeRate X Y) : NearSlope X Y r := by
  apply (trace_neighborhood Y _).mpr
  intro ε hε
  obtain ⟨Z,v⟩ := lt_iSup_iff.mp (h.trans_le (iInf_le _ (⟨ε,hε⟩ : Set.Ioi (0:ℝ))))
  have hz := Z.2.1.1
  rw [rate_eq_blocks (plain_stable X Z.val (fun i => (hx i).2) (fun i => (hz i).2)),
    lt_sSup_iff] at v
  obtain ⟨_,⟨z,p,rfl⟩,q⟩ := v
  exact ⟨Z.val,⟨hz,z,p,lt_of_not_ge fun t => q.not_ge (ENNReal.ofReal_le_ofReal t)⟩,Z.2.2⟩

omit [DecidableEq J] [Fintype ι] in
theorem mixed_row_states (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsQuantumState σ)
    {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) (i : ι) : IsQuantumState (mixedRows Y σ b i) :=
  mixture_state (hy i) hσ hb

theorem line_le_neighborhood (X : ι → Sq I) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsQuantumState σ) (f : ∀ b ∈ Set.Ioo (0:ℝ) 1, P (mixedRows Y σ b)) :
    (⨅ b : Set.Ioo (0:ℝ) 1, asymptoticRateOf (plainBlocks X (mixedRows Y σ b))) ≤
      neighborhoodRate X Y P := by
  have hf : ∃ᶠ Z in 𝓝 Y, ∃ b : Set.Ioo (0:ℝ) 1, Z = mixedRows Y σ b := by
    apply (mixedRows_limit Y σ).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with b hb
    exact ⟨⟨b,hb⟩,rfl⟩
  apply le_iInf
  intro ε
  obtain ⟨_,⟨b,rfl⟩,v⟩ := (trace_neighborhood Y _).mp hf ε ε.2
  exact (iInf_le _ b).trans (le_iSup_of_le
    ⟨_,⟨mixed_row_states hy hσ b.2,f b b.2⟩,v⟩ le_rfl)

variable [Nonempty ι]

theorem free_rate_bound {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {B : ι → Sq D}
    (hx : ∀ i, IsQuantumState (X i)) (hb : ∀ i, IsFaithfulState (B i)) (e : Exact Y B) :
    freeRate X Y ≤ asymptoticRateOf (plainBlocks X B) := by
  rw [rate_eq_blocks (plain_stable X B (fun i => (hx i).2) (fun i => (hb i).2)),
    StateMixtures.le_real_sup_iff]
  intro u hu
  by_contra! hl
  obtain ⟨s,h1,h2⟩ := exists_between hl
  have e1 : ENNReal.ofReal s.toReal = s :=
    ENNReal.ofReal_toReal (h2.trans_le le_top).ne
  have v := near_slope_push (near_slope_of_lt hx (e1.trans_lt h2)) e
  have t := near_slope_upper hx hb ENNReal.toReal_nonneg v u hu
  exact h1.not_ge (e1.symm.trans_le (ENNReal.ofReal_le_ofReal t))

theorem free_rate_common (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (sy : SameRange Y) :
    freeRate X Y = asymptoticRateOf (plainBlocks X Y) := by
  obtain ⟨d,B,hb,yb,back,hd,_⟩ := row_support_dimension hy sy
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply le_antisymm
  · rw [mean_plain_rebase (exact_id X) (exact_id X) yb back]
    exact free_rate_bound hx hb yb
  apply le_iInf
  intro ε
  refine le_iSup_of_le ⟨Y,⟨hy,trivial⟩,fun i => ?_⟩ le_rfl
  simp only [sub_self,halfTrace,CFC.abs_zero,trace_zero,Complex.zero_re,zero_div]
  exact ε.2

theorem free_rate_line [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsFaithfulState σ) :
    freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1,
      asymptoticRateOf (plainBlocks X (mixedRows Y σ b)) := by
  refine le_antisymm (le_iInf fun b => ?_)
    (line_le_neighborhood X hy hσ.isQuantumState (fun _ _ => trivial))
  exact free_rate_bound hx (mixedRows_faithful hy hσ b.2) (mixedRows_exact hy hσ.isQuantumState b.2)

theorem free_rate_interior [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    freeRate X Y = interiorRate X Y τ σ := by
  rw [interior_rate_target hx hy hτ hσ,free_rate_line hx hy hσ]

end QuantumCommon
