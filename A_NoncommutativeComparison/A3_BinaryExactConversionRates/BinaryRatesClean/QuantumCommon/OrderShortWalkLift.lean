import QuantumCommon.OrderShortWalkPeak
import QuantumCommon.OrderShortWalk

/-! Transfer the entire discrete walk to the output after reducing a
nonorthogonal auxiliary pair. The same positive map and the same two
reduced operators are used at every integer. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

theorem short_walk_order {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {R V : Sq J} {A B : Sq I} {a : ℝ}
    (T : PositiveTP J I) (hr : R.PosSemidef) (hv : V.PosSemidef)
    (ha : 0 < a) (hA : (A - (a:ℂ) • T.act R).PosSemidef)
    (hB : (B - (a:ℂ) • T.act V).PosSemidef) (z : ℤ) :
    a * walkMass R V z ≤ walkMass A B z := by
  let u : ℂ := (((2:ℝ)^z):ℂ)
  let v : ℂ := (((2:ℝ)^(-z)):ℂ)
  have hu : 0 ≤ u := by unfold u; exact_mod_cast (show (0:ℝ) ≤ 2^z by positivity)
  have hw : 0 ≤ v := by unfold v; exact_mod_cast (show (0:ℝ) ≤ 2^(-z) by positivity)
  have hrV : walkMass R V z ∈ commonTraces (u • R) (v • V) :=
    (common_trace_max (hr.smul hu) (hv.smul hw)).1
  obtain ⟨W,hW,hR,hV,e⟩ := hrV
  have hup : (u • A - (a:ℂ) • T.act (u • R)).PosSemidef := by
    rw [map_smul,smul_comm (a:ℂ) u,← smul_sub]
    exact hA.smul hu
  have hvp : (v • B - (a:ℂ) • T.act (v • V)).PosSemidef := by
    rw [map_smul,smul_comm (a:ℂ) v,← smul_sub]
    exact hB.smul hw
  refine le_csSup ⟨_,subtrace_le⟩ ⟨_,(T.positive W hW).smul (show (0:ℂ) ≤ (a:ℂ)
    by exact_mod_cast ha.le),order_map_mono T ha hup hR,order_map_mono T ha hvp hV,?_⟩
  rw [trace_smul,T.trace_eq W,smul_eq_mul,Complex.re_ofReal_mul,e]

theorem short_walk_lift {J : Type} [Fintype J] [DecidableEq J]
    {K L : Sq J} {x : ℝ} {i j : ℕ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hne : K * L ≠ 0)
    (h : fixedBlocks (crossPair x x) (binaryRows criticalA criticalB)
      (binaryRows K L) i j) :
    ∃ R V : Sq J, R.PosSemidef ∧ V.PosSemidef ∧ R ≠ 0 ∧ supportedIn R V ∧
      (∀ z : ℤ, x^i * walkMass R V z ≤
        walkMass (tpow criticalA j ⊗ₖ R) (tpow criticalB j ⊗ₖ V) z) ∧
      ∃ z : ℤ, 0 < walkMass R V z ∧ ∀ k, walkMass R V k ≤ walkMass R V z := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨T,hA,hB⟩ := source_common_map hx' hx' hk hl h
  have hp := pow_pos hx.1 i
  obtain ⟨R,V,hr,hv,hrn,_,hs,_,hR,hV⟩ := domain_reduce T (tpow_psd criticalA_state.1 j)
    (tpow_psd criticalB_state.1 j) hp hp hA hB hk.1 hl.1 hne
  exact ⟨R,V,hr,hv,hrn,hs,short_walk_order T hr hv hp hR hV,short_walk_peak hr hv hrn hs⟩

end QuantumCommon
