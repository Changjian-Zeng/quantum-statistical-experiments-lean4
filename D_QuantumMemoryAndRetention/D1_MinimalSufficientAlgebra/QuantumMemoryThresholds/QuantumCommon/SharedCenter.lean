import QuantumCommon.SignedCompress
import QuantumCommon.FaithfulCenter

/-! Fixed catalyst rates are unchanged under lossless source re-encoding.
In particular all rows may have the same singular support. -/
namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d r : ℕ} {X : Experiment h a} {Z : Experiment h r}
    {Y : Experiment h b} {K : Experiment h d}

theorem fixed_rate_precompose (hz : ExactConvertible X Z) (Y : Experiment h b)
    (K : Experiment h d) : catalyticAsymptoticRate Z Y K ≤ catalyticAsymptoticRate X Y K := by
  apply asymptoticRateOf_mono
  intro n m hf
  exact ((hz.tensorPow n).tensor (ExactConvertible.refl K)).trans hf

theorem active_rate_precompose (hz : ExactConvertible X Z) (Y : Experiment h b)
    (T : Finset (Fin h)) : subsetAsymptoticRate T Z Y ≤ subsetAsymptoticRate T X Y := by
  apply asymptoticRateOf_mono
  intro n m hf
  obtain ⟨Φ,hΦ⟩ := hz.tensorPow n
  exact SubsetExactConvertible.trans (Y := expTensorPow Z n) ⟨Φ,fun i _ => hΦ i⟩ hf

theorem source_equality_iff (hz : ExactConvertible X Z) (hw : ExactConvertible Z X)
    (i k : Fin h) : X i = X k ↔ Z i = Z k := by
  obtain ⟨Φ,hΦ⟩ := hz
  obtain ⟨Ψ,hΨ⟩ := hw
  exact ⟨fun e => by rw [← hΦ i,← hΦ k,e], fun e => by rw [← hΨ i,← hΨ k,e]⟩

/-- All hypotheses share a support. They may repeat or have singular density matrices. -/
theorem shared_center_rate (hb : 0 < b) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K) :
    catalyticAsymptoticRate X Y K =
      ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y := by
  by_cases hh : 0 < h
  · obtain ⟨r,Z,hz,hxz,hzx⟩ := compress_shared hh hx he
    have eq := le_antisymm (fixed_rate_precompose hzx Y K) (fixed_rate_precompose hxz Y K)
    rw [eq, faithful_center_rate hb hz hy hk D]
    exact iInf_congr fun j => le_antisymm (active_rate_precompose hxz _ _) (active_rate_precompose hzx _ _)
  · have hf : IsFaithfulExperiment X := fun i => (hh (Nat.zero_le _ |>.trans_lt i.isLt)).elim
    exact faithful_center_rate hb hf hy hk D

theorem shared_fixed_positive (hb : 0 < b) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate X Y K ↔
      (∀ i k, Coactive D i k → X i = X k → Y i = Y k) ∧
      (∀ i k, Relation.EqvGen (Coactive D) i k →
        LinearMap.range (Y i).mulVecLin = LinearMap.range (Y k).mulVecLin) := by
  by_cases hh : 0 < h
  · obtain ⟨r,Z,hz,hxz,hzx⟩ := compress_shared hh hx he
    have eq := le_antisymm (fixed_rate_precompose hzx Y K) (fixed_rate_precompose hxz Y K)
    rw [eq, faithful_fixed_positive hb hz hy hk D]
    simp only [source_equality_iff hxz hzx]
  · have hf : IsFaithfulExperiment X := fun i => (hh (Nat.zero_le _ |>.trans_lt i.isLt)).elim
    exact faithful_fixed_positive hb hf hy hk D

theorem shared_center_entry (hb : 0 < b) (hd : 0 < d) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K,
      catalyticAsymptoticRate X Y K =
        ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  exact ⟨D,shared_center_rate hb hx he hy hk D⟩

end QuantumCommon
