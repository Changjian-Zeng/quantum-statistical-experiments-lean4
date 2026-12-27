import SourceInterior
import InteriorTarget
import CommonRanges

/-! A strict gain into a faithful target allows a common-support return,
including at singular sources. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder

section General
variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I}

/-- A positive input-output gap absorbs the fixed cost of correcting a
small change of the input rows. -/
theorem strict_near_source [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (hτ : IsFaithfulState τ) (h : StrictGain X Y) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), StrictGain (mixedRows X τ t) Y := by
  obtain ⟨n,m,hn,hm,g⟩ := h
  have hg : ∃ z ∈ blockSlopes (plainBlocks X Y), 1 < z :=
    ⟨(m:ℝ)/n,⟨n,m,hn,g,rfl⟩,(one_lt_div (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hm)⟩
  have hs : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i, IsQuantumState (mixedRows X τ t i) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht i
    exact mixture_state (hx i) hτ.isQuantumState ht
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i j, X i = X j → mixedRows X τ t i = mixedRows X τ t j :=
    Eventually.of_forall fun _ _ _ e => by simp only [mixedRows,e]
  obtain ⟨a,b,ha,hb,hg'⟩ := stable_source_slope hx hy hs
    (tendsto_pi_nhds.mp (mixedRows_limit X τ)) he 1 zero_le_one hg
  have hab : a < b := by exact_mod_cast (one_lt_div (Nat.cast_pos.mpr ha)).mp hb
  exact hg'.mono fun _ g' => ⟨a,b,ha,hab,g'⟩

omit [DecidableEq I] in
private theorem nonempty_of_unit_trace {D : Sq I} (h : D.trace = 1) : Nonempty I := by
  by_contra e
  let _ : IsEmpty I := not_nonempty_iff.mp e
  have z : D = 0 := by ext i; exact isEmptyElim i
  exact zero_ne_one (by simpa only [z,trace_zero] using h : (0:ℂ) = 1)
end General

section FiniteRows
variable {r a b : ℕ} [Nonempty (Fin r)] {X : Fin r → Sq (Fin a)}
    {Y : Fin r → Sq (Fin b)} {τ : Sq (Fin a)}

/-- Precompose the return channel for a faithful mixture with the reset
channel, leaving the auxiliary rows unchanged. -/
theorem mixed_common_return (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (hτ : IsFaithfulState τ) (h : StrictGain X Y) :
    CommonReturn X Y := by
  obtain ⟨j⟩ := ‹Nonempty (Fin r)›
  let _ : Nonempty (Fin b) := nonempty_of_unit_trace (hy j).2
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t,ht,hg⟩ := (ht.and (strict_near_source hx hy hτ h)).exists
  have hf := mixedRows_faithful hx hτ ht
  have hr := (common_range_bounds (fun i => (hf i).isQuantumState) (faithful_same_range hf)
    (fun i => (hy i).isQuantumState) (faithful_same_range hy) j).1 hg
  exact common_return_push (mixedRows_exact hx hτ.isQuantumState ht) (exact_id Y) hr.2

theorem strict_common_return (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (h : StrictGain X Y) : CommonReturn X Y := by
  obtain ⟨j⟩ := ‹Nonempty (Fin r)›
  let _ : Nonempty (Fin a) := nonempty_of_unit_trace (hx j).2
  have ne : (Fintype.card (Fin a) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : IsFaithfulState ((Fintype.card (Fin a) : ℝ)⁻¹ • (1 : Sq (Fin a))) := by
    refine ⟨PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)),?_⟩
    rw [trace_smul,trace_one,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,inv_mul_cancel₀ ne]
  exact mixed_common_return hx hy ht h

end FiniteRows
end QuantumCommon
