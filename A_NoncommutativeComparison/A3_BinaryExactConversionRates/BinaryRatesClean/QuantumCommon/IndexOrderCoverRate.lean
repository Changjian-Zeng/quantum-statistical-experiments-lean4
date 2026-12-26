import QuantumCommon.IndexOrderCover
import QuantumCommon.IndexOrderRateMinimum
import QuantumCommon.RateEdges

/-! Exact rates of finite covers, with the endpoint determined by one
member of the cover and the extended supremum given by an infimum. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory CatalystCenterPetz
open scoped ENNReal
set_option maxHeartbeats 600000

variable {τ E I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {R : E → Set τ} {r : ℝ}

def indexOnSet (X : τ → Sq I) (Y : τ → Sq J) (S : Set τ) :=
  indexCovered (fun i : S => X i.val) (fun i : S => Y i.val)

theorem indexAcross_covered (R : E → Set τ) (hx : ∀ i, (X i).trace = 1)
    (hy : ∀ i, (Y i).trace = 1) : coveredByStable (indexAcross R X Y) := by
  refine ⟨fun n => Or.inl ((plain_stable X Y hx hy).empty n),?_⟩
  rintro n m (h|⟨K,f,d,D,hd,hs,h⟩)
  · exact ⟨_,plain_stable X Y hx hy,h,fun _ _ g => Or.inl g⟩
  · exact ⟨_,fixed_stable X Y D hx hy,h,fun _ _ g => Or.inr ⟨K,f,d,D,hd,hs,g⟩⟩

theorem indexOnSet_covered (S : Set τ) (hx : ∀ i, (X i).trace = 1)
    (hy : ∀ i, (Y i).trace = 1) : coveredByStable (indexOnSet X Y S) := by
  let A := fun i : S => X i.val
  let B := fun i : S => Y i.val
  have hA : ∀ i, (A i).trace = 1 := fun i => hx i.val
  have hB : ∀ i, (B i).trace = 1 := fun i => hy i.val
  refine ⟨fun n => Or.inl ((plain_stable A B hA hB).empty n),?_⟩
  rintro n m (h|⟨K,f,d,D,hd,hs,h⟩)
  · exact ⟨_,plain_stable A B hA hB,h,fun _ _ g => Or.inl g⟩
  · exact ⟨_,fixed_stable A B D hA hB,h,fun _ _ g => Or.inr ⟨K,f,d,D,hd,hs,g⟩⟩

theorem indexAcross_rate_le (R : E → Set τ) (X : τ → Sq I) (Y : τ → Sq J) (e : E) :
    asymptoticRateOf (indexAcross R X Y) ≤ asymptoticRateOf (indexOnSet X Y (R e)) := by
  apply sSup_le
  rintro _ ⟨r,⟨hr,h⟩,rfl⟩
  apply ofReal_le_asymptoticRateOf
  refine ⟨hr,fun t ht => ?_⟩
  obtain ⟨N,hN⟩ := h t ht
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,hm,hf⟩ := hN n hn
  exact ⟨m,hm,indexAcross_restrict hf e⟩

variable [Fintype E]

theorem indexAcross_floor_iff (hc : ∀ i, ∃ e, i ∈ R e) :
    EventuallyFloor (indexAcross R X Y) r ↔
      ∀ e, EventuallyFloor (indexOnSet X Y (R e)) r := by
  constructor
  · rintro ⟨N,hN⟩ e
    exact ⟨N,fun n hn => indexAcross_restrict (hN n hn) e⟩
  · intro h
    choose N hN using h
    refine ⟨Finset.univ.sup N,fun n hn => indexAcross_assemble hc fun e => ?_⟩
    exact hN e n ((Finset.le_sup (f := N) (Finset.mem_univ e)).trans hn)

theorem indexAcross_rates_iff [Nonempty E] (hc : ∀ i, ∃ e, i ∈ R e) :
    r ∈ eventualRates (indexAcross R X Y) ↔
      ∀ e, r ∈ eventualRates (indexOnSet X Y (R e)) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact ⟨fun hr f => ⟨hr.1,(indexAcross_floor_iff hc).mp hr.2 f⟩,
    fun h => ⟨(h e).1,(indexAcross_floor_iff hc).mpr fun f => (h f).2⟩⟩

theorem indexAcross_rates_min [Nonempty E] (hc : ∀ i, ∃ e, i ∈ R e)
    (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    ∃ e, eventualRates (indexAcross R X Y) = eventualRates (indexOnSet X Y (R e)) :=
  indexOrder_rates_minimum (fun e => indexOnSet X Y (R e))
    (fun e => indexOnSet_covered (R e) hx hy) (fun _ => indexAcross_rates_iff hc)

theorem indexAcross_rate_inf (hc : ∀ i, ∃ e, i ∈ R e)
    (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    asymptoticRateOf (indexAcross R X Y) =
      ⨅ e, asymptoticRateOf (indexOnSet X Y (R e)) := by
  refine le_antisymm (le_iInf (indexAcross_rate_le R X Y)) ?_
  cases isEmpty_or_nonempty E with
  | inl h =>
    have he : indexAcross R X Y = fun _ _ => True := by
      funext n m
      exact propext (iff_true_intro (indexAcross_assemble hc fun e => isEmptyElim e))
    rw [he,unrestricted_rate_top]
    exact le_top
  | inr h =>
    obtain ⟨e,he⟩ := indexAcross_rates_min hc hx hy
    exact iInf_le_of_le e (indexOrder_rate_eq (indexAcross_covered R hx hy)
      (indexOnSet_covered _ hx hy) he).ge

end QuantumCommon
