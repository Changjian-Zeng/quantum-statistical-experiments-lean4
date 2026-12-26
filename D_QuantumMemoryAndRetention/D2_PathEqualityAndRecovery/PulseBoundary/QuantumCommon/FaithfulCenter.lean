import QuantumCommon.SignedCenter
import QuantumCommon.LocalReduction
import QuantumCommon.SignedLocal

/-! Exact fixed-catalyst rates for faithful sources, including repeated rows. -/
namespace QuantumCommon
open CatalystCenterPetz
open scoped ENNReal
variable {h a b d : ℕ} {X : Experiment h a} {Y : Experiment h b} {K : Experiment h d}

set_option maxHeartbeats 1500000 in
theorem equality_on_active (hx : IsFaithfulExperiment X) (hy : IsValidExperiment Y)
    (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K)
    (hr : 0 < catalyticAsymptoticRate X Y K) (j : Fin D.m) :
    ∀ i ∈ D.activeSet j, ∀ k ∈ D.activeSet j, X i = X k → Y i = Y k := by
  rw [fixed_rate_native, positive_iff_one (fixed_native_stable X Y K hx.isValid hy)] at hr
  obtain ⟨n,_,hf⟩ := hr
  intro i hi k hki e
  obtain ⟨r,_,π,hπ,Φ,hΦ⟩ := local_active_channel hx hy hk D j ⟨i,hi⟩ hf
  have hki' := hΦ k hki
  rw [← e] at hki'
  apply one_copy_injective
  exact local_equal (isValidExperiment_expTensorPow hx.isValid n i)
    (isValidExperiment_expTensorPow hy 1 i) (isValidExperiment_expTensorPow hy 1 k)
    (hπ i) (hπ k) Φ (hΦ i hi) hki'

/-- A separate representative set suffices for each central block.
No global equality preservation or source injectivity is assumed. -/
theorem faithful_center_rate (hb : 0 < b) (hx : IsFaithfulExperiment X)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K) :
    catalyticAsymptoticRate X Y K =
      ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y := by
  refine le_antisymm ?_ (catalyticAsymptoticRate_ge_iInf_activeSet hb X Y K hy hk D.toCentralDecomp)
  by_cases hr : 0 < catalyticAsymptoticRate X Y K
  · apply le_iInf
    intro j
    have he := equality_on_active hx hy hk D hr j
    rw [(fixed_rate_forms X Y K hx.isValid hy).1]
    apply sSup_le
    rintro _ ⟨_,⟨n,m,hn,hf,rfl⟩,rfl⟩
    exact fixed_slope_under_local_equality hb hx hy hk D j he hn hf
  · exact (le_of_not_gt hr).trans bot_le

/-- Equality is tested on pairs in one active set. Equality of supports
propagates along the entire component. -/
theorem faithful_fixed_positive (hb : 0 < b) (hx : IsFaithfulExperiment X)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate X Y K ↔
      (∀ i k, Coactive D i k → X i = X k → Y i = Y k) ∧
      (∀ i k, Relation.EqvGen (Coactive D) i k →
        LinearMap.range (Y i).mulVecLin = LinearMap.range (Y k).mulVecLin) := by
  constructor
  · intro hr
    constructor
    · rintro i k ⟨j,hi,hk'⟩
      exact equality_on_active hx hy hk D hr j i hi k hk'
    · rw [faithful_center_rate hb hx hy hk D] at hr
      intro i k e
      induction e with
      | rel i k h =>
        obtain ⟨j,hi,hk'⟩ := h
        have hp : 0 < subsetAsymptoticRate (D.activeSet j) X Y :=
          hr.trans_le (iInf_le _ j)
        exact faithful_common_range
          (fun t : ↥(D.activeSet j) => ((center_faithful_iff X).mp hx t).1)
          (active_support_tests hx.isValid hy _ hp) ⟨i,hi⟩ ⟨k,hk'⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rintro ⟨he,hs⟩
    exact fixed_positive_of_coactive hb hx.isValid hy hk D he
      (fun i k e => hs i k (.rel i k e))

theorem faithful_center_entry (hb : 0 < b) (hd : 0 < d) (hx : IsFaithfulExperiment X)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K,
      catalyticAsymptoticRate X Y K =
        ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  exact ⟨D,faithful_center_rate hb hx hy hk D⟩

end QuantumCommon
