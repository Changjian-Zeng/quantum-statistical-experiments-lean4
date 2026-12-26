import QuantumCommon.MeanJoint
import QuantumCommon.IndexBasic
import QuantumCommon.IndexOrder
import QuantumCommon.IndexEntireFrameSquare
import QuantumCommon.MeanExchange

/-! Comparison of the second moment of the continued profile with the
quadratic mean. The two logarithms have the same scaling factor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Sq I} {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ}

theorem indexDominated (ha : A.PosDef) (hb : IsQuantumState B) : supportedIn B A := by
  obtain ⟨_,hp,hs⟩ := mean_psd_scale ha hb.1
  exact domain_of_scaled hp hs

theorem indexLog_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a = Real.log b ↔ a = b := by
  constructor
  · intro e
    simpa only [Real.exp_log ha,Real.exp_log hb] using congrArg Real.exp e
  · exact fun e => congrArg _ e

theorem indexRate_quadratic (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hxi : (X i).PosDef) (hxj : (X j).PosDef)
    (hyi : (Y i).PosDef) (hyj : (Y j).PosDef) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    Real.log (indexQuadratic (X i) (X j)) =
      r * Real.log (indexQuadratic (Y i) (Y j)) := by
  have := mean_state_space (hx i)
  have := mean_state_space (hy i)
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair hxi hxj
  obtain ⟨U,e,hu,he,ec,ed⟩ := exists_congruence_pair hyi hyj
  rw [indexQuadratic_coordinates hxi hv hd ea eb, indexQuadratic_coordinates hyi hu he ec ed]
  refine indexCurve_extend (a := fun i => Real.log (d i)) (b := fun j => Real.log (e j))
    (colMass_pos hv) (colMass_pos hu) ?_ 2
  intro s hs
  have h := indexOrder_profile i j hx hy hr hf hg hl hk hs
  rw [profile_faithful_coordinates hv hd ea eb hs,
    profile_faithful_coordinates hu he ec ed hs] at h
  simpa only [indexCurve, pressure, mul_comm s] using h

/-- Faithfulness is only needed on the two observed rows. -/
theorem indexRate_commute (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hxi : (X i).PosDef) (hxj : (X j).PosDef)
    (hyi : (Y i).PosDef) (hyj : (Y j).PosDef) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    Commute (X i) (X j) ↔ Commute (Y i) (Y j) := by
  have hs := fun k => indexDominated hxi (hx k)
  have ht := fun k => indexDominated hyi (hy k)
  have hx' := zero_lt_one.trans_le (mean_dominant_score i j hx hs).1
  have hy' := zero_lt_one.trans_le (mean_dominant_score i j hy ht).1
  have gx := indexQuadratic_comparison hxi hxj.1
  have gy := indexQuadratic_comparison hyi hyj.1
  rw [← gx.2, ← gy.2, ← indexLog_eq_iff hx' (hx'.trans_le gx.1),
    ← indexLog_eq_iff hy' (hy'.trans_le gy.1),
    mean_reciprocal_scores i j hx hy hs ht hf hg hr hl hk,
    indexRate_quadratic i j hx hy hxi hxj hyi hyj hr hf hg hl hk]
  exact ⟨mul_left_cancel₀ hr.ne',congrArg (r * ·)⟩

end QuantumCommon
