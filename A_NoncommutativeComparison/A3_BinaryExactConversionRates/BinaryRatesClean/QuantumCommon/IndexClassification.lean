import QuantumCommon.IndexRefinement
import QuantumCommon.IndexOrderBadCover

/-! Universal comparison of two systems of local support requirements.
If one required set is missed, even the rate implication fails by an
arbitrary factor at a fixed alphabet size. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {τ E H : Type} [Fintype τ] [Nonempty τ] [Fintype E]
    {R : E → Set τ} {S : H → Set τ}

theorem indexAcross_gap (hc : ∀ i, ∃ a, i ∈ R a) (h : ¬ IndexDominates R S) :
    ∃ (I : Type) (_f : Fintype I) (_d : DecidableEq I),
    ∀ K : ℕ, 0 < K → ∃ X Y : τ → Sq I,
      (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧
      (∀ n, indexAcross R X Y n n ∧ indexAcross R Y X n n) ∧
      (1:ℝ) ∈ eventualRates (indexAcross R X Y) ∧
      (1:ℝ) ∈ eventualRates (indexAcross R Y X) ∧
      (∀ n m, indexAcross S X Y n m → K*m ≤ n) ∧
      1/(K:ℝ) ∈ upperBounds (eventualRates (indexAcross S X Y)) := by
  obtain ⟨b,σ,f,d,w,e,hb⟩ := indexMissing_edge hc h
  refine ⟨σ → Bool,inferInstance,inferInstance,fun K hK => ?_⟩
  obtain ⟨t,ht,hs⟩ := indexBit_amplify σ K
  have g : ∀ n m, indexAcross S (indexBadX e t) (indexBadY e t) n m → K*m ≤ n := by
    intro n m u
    have v := indexCovered_subfamily e (indexAcross_restrict u b)
    apply hs n m
    simpa only [indexBadX_on,indexBadY_on] using v
  exact ⟨indexBadX e t,indexBadY e t,
    fun i => ⟨indexBadX_pos e ht i,(indexBadX_state e ht i).2⟩,
    fun i => ⟨indexBadY_pos e ht i,(indexBadY_state e ht i).2⟩,
    indexBad_across e hc hb t,(indexBad_rates e hc hb t).1,
    (indexBad_rates e hc hb t).2,g,indexGap_upper hK g⟩

/-- The same containment test characterizes single-copy conversion,
conversion at every length, and inclusion of the full set of rates. -/
theorem indexAcross_order_iff (hc : ∀ i, ∃ a, i ∈ R a) :
    IndexDominates R S ↔
      ∀ (I : Type) [Fintype I] [DecidableEq I] (X Y : τ → Sq I),
        (∀ i, State (X i)) → (∀ i, State (Y i)) →
        indexAcross R X Y 1 1 → indexAcross S X Y 1 1 := by
  refine ⟨fun hr _ _ _ _ _ _ _ t => indexAcross_mono hr t,fun hall => ?_⟩
  by_contra h
  obtain ⟨I,f,d,hg⟩ := indexAcross_gap hc h
  obtain ⟨X,Y,hx,hy,ha,_,_,hb,_⟩ := hg 2 (by decide)
  have hbad := hb 1 1 (hall I X Y hx hy (ha 1).1)
  norm_num at hbad

theorem indexAcross_rate_order_iff (hc : ∀ i, ∃ a, i ∈ R a) :
    IndexDominates R S ↔
      ∀ (I : Type) [Fintype I] [DecidableEq I] (X Y : τ → Sq I),
        (∀ i, State (X i)) → (∀ i, State (Y i)) →
        eventualRates (indexAcross R X Y) ⊆ eventualRates (indexAcross S X Y) := by
  refine ⟨fun hr _ _ _ _ _ _ _ => indexAcross_mono_rates hr,fun hall => ?_⟩
  by_contra h
  obtain ⟨I,f,d,hg⟩ := indexAcross_gap hc h
  obtain ⟨X,Y,hx,hy,_,ha,_,_,hb⟩ := hg 2 (by decide)
  have hbad := hb (hall I X Y hx hy ha)
  norm_num at hbad

end QuantumCommon
