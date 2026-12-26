import QuantumCommon.MeanContraction
import QuantumCommon.MeanDualPetz

/-! A single quadratic moment detects exact recovery of an entire
experiment once a forward channel is given. Individual rows may
be singular. Only the sums are required to be positive definite. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R X : Sq I} {S Y : Sq J} {T : CPTPMap I J} {U : CPTPMap J I}

variable {τ : Type} [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

def meanMoment (A : τ → Sq I) : ℝ := ∑ i, meanPair (∑ j, A j) (A i) (A i)

omit [Fintype I] [DecidableEq I] in
theorem mean_sum_rest (ha : ∀ i, (A i).PosSemidef) (i : τ) :
    ((∑ j, A j) - A i).PosSemidef := by
  classical
  have h := posSemidef_sum (Finset.univ.erase i) (x := A) (fun j _ => ha j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
  exact h

theorem mean_sum_apply (ht : ∀ i, T.apply (A i) = B i) :
    T.apply (∑ j, A j) = ∑ j, B j := by
  change T.toLinearMap (∑ j, A j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => ht i)

theorem mean_moment_defect (ha : ∀ i, (A i).PosSemidef)
    (hr : (∑ i, A i).PosDef) (hs : (∑ i, B i).PosDef)
    (ht : ∀ i, T.apply (A i) = B i) (h : meanAdjoint T (∑ i, A i) (∑ i, B i) U) :
    (∑ i, meanPair (∑ j, A j) (A i - U.apply (B i)) (A i - U.apply (B i)))
      ≤ meanMoment A - meanMoment B := by
  rw [meanMoment,meanMoment,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← ht i]
  exact mean_residual_bound h hr hs (ha i) (mean_sum_rest ha i)

theorem mean_moment_order (ha : ∀ i, (A i).PosSemidef)
    (hr : (∑ i, A i).PosDef) (hs : (∑ i, B i).PosDef)
    (h : Exact A B) : meanMoment B ≤ meanMoment A := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨U,hu⟩ := mean_petz_exists T hr hs (mean_sum_apply ht)
  apply Finset.sum_le_sum
  intro i _
  rw [← ht i]
  exact mean_contraction hu hr hs (ha i) (mean_sum_rest ha i)

theorem mean_moment_iff (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (hr : (∑ i, A i).PosDef) (hs : (∑ i, B i).PosDef)
    (ht : ∀ i, T.apply (A i) = B i) :
    (Exact B A ↔ meanMoment A = meanMoment B) ∧
    ∃ U : CPTPMap J I, meanAdjoint T (∑ i, A i) (∑ i, B i) U ∧
      (Exact B A ↔ ∀ i, U.apply (B i) = A i) := by
  obtain ⟨U,h⟩ := mean_petz_exists T hr hs (mean_sum_apply ht)
  have hh : Exact B A → meanMoment A = meanMoment B :=
    fun h' => le_antisymm (mean_moment_order hb hs hr h')
      (mean_moment_order ha hr hs ⟨T,ht⟩)
  have hg : meanMoment A = meanMoment B → ∀ i, U.apply (B i) = A i := by
    intro e
    have hp (i : τ) := (ha i).1.sub (U.apply_posSemidef (hb i)).1
    have hn (i : τ) := mean_pair_pos hr (hp i)
    have z := mean_moment_defect ha hr hs ht h
    rw [e,sub_self] at z
    have hz := le_antisymm z (Finset.sum_nonneg (fun i _ => hn i))
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (mean_pair_zero hr (hp i) hi)).symm
  exact ⟨⟨hh,fun e => ⟨U,hg e⟩⟩,U,h,fun g => hg (hh g),fun hf => ⟨U,hf⟩⟩

end QuantumCommon
