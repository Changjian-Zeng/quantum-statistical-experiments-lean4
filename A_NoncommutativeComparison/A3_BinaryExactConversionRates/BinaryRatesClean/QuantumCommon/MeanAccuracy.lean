import QuantumCommon.MeanFull
import QuantumCommon.MeanBlockTest
import QuantumCommon.MeanDualTest

/-! The same reverse channel works for every family of binary tests,
which may be chosen after the reconstruction map is fixed. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

def MeanAccuracy (A : τ → Sq I) (B : τ → Sq J) (U : CPTPMap J I) : Prop :=
  ∀ E : τ → Sq I, (∀ i, BinaryEffect (E i)) →
    4 * (∑ i, ((A i - U.apply (B i)) * E i).trace.re ^ 2) ≤
      (∑ i, A i).trace.re * (meanMoment A - meanMoment B)

theorem mean_test_restore_definite (ha : ∀ i, (A i).PosSemidef)
    (hr : (∑ i, A i).PosDef) (hs : (∑ i, B i).PosDef) (h : Exact A B) :
    ∃ U : CPTPMap J I, MeanAccuracy A B U := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨U,hu⟩ := mean_petz_exists T hr hs (mean_sum_apply ht)
  refine ⟨U,fun E he => ?_⟩
  have htr := (Complex.nonneg_iff.mp hr.posSemidef.trace_nonneg).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_moment_defect ha hr hs ht hu) htr)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← ht i]
  have hz : (A i - U.apply (T.apply (A i))).trace = 0 := by
    rw [trace_sub,U.apply_trace,T.apply_trace,sub_self]
  exact mean_test_bound_zero hr
    ((ha i).1.sub (U.apply_posSemidef (T.apply_posSemidef (ha i))).1) hz (he i).1 (he i).2

omit [Fintype τ] in
theorem mean_push_channel (V : Matrix I J ℂ) (hv : Vᴴ * V = 1) :
    ∃ T : CPTPMap J I, ∀ Z, T.apply Z = V * Z * Vᴴ := by
  have ht : ∑ _ : Fin 1, Vᴴ * V = 1 := by simp [hv]
  refine ⟨⟨⟨1, fun _ => V⟩,ht⟩,fun Z => ?_⟩
  change (∑ _ : Fin 1, V * Z * Vᴴ) = _
  simp

theorem mean_test_restore [Nonempty I] (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (h : Exact A B) :
    ∃ U : CPTPMap J I, MeanAccuracy A B U := by
  by_cases hz : (∑ i, A i) = 0
  · obtain ⟨U,hu⟩ := (mean_zero_reverse h ha hb hz).mpr (Or.inl inferInstance)
    refine ⟨U,fun _ _ => ?_⟩
    simp [hu,hz]
  obtain ⟨K,f,d,n,V,hv,he,hc,hk,_,hca,hc'⟩ := mean_cut_exists ha hz
  obtain ⟨L,g,e,m,W,_,_,_,hl,hbd,_,hd'⟩ := mean_cut_exists hb
    (mt (mean_total_zero_iff h ha hb).mpr hz)
  obtain ⟨U,hu⟩ := mean_test_restore_definite hc hk hl (exact_trans hca (exact_trans h hbd))
  obtain ⟨C,hC⟩ := hbd
  obtain ⟨D,hD⟩ := mean_push_channel V hv
  refine ⟨D.comp (U.comp C),fun E hE => ?_⟩
  have z := hu (fun i => Vᴴ * E i * V) (fun i => mean_compress_effect V hv (hE i))
  rw [hc',hd',mean_compress_sum_trace V he] at z
  refine le_trans (le_of_eq ?_) z
  apply congrArg (fun x : ℝ => 4*x)
  apply Finset.sum_congr rfl
  intro i _
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,hC,hD,
    mean_compress_residual V (ha i).1 (he i)]

end QuantumCommon