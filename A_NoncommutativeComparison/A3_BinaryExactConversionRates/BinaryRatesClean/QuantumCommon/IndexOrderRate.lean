import QuantumCommon.IndexOrderEquivalence
import QuantumCommon.SupportLimit
import QuantumCommon.RateSup

/-! Exact eventual feasibility is tested pair by pair. For a finite nonempty
family any finite least upper bound is attained as a least upper bound on
one pair, even when other pairs have unbounded rates. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ENNReal
set_option maxHeartbeats 600000

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {b r : ℝ}

def indexPairRelation (X : τ → Sq I) (Y : τ → Sq J) (i j : τ) :=
  sharedBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j))

theorem indexPair_covered (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (i j : τ) : coveredByStable (indexPairRelation X Y i j) := by
  apply shared_covered
  · intro t
    fin_cases t
    · exact hx i
    · exact hx j
  · intro t
    fin_cases t
    · exact hy i
    · exact hy j

theorem indexAllPairs_covered (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    coveredByStable (indexAllPairs X Y) := by
  refine ⟨fun n => Or.inl ((plain_stable X Y hx hy).empty n),?_⟩
  rintro n m (h|⟨K,f,d,D,hd,hs,h⟩)
  · exact ⟨_,plain_stable X Y hx hy,h,fun _ _ g => Or.inl g⟩
  · exact ⟨_,fixed_stable X Y D hx hy,h,fun _ _ g => Or.inr ⟨K,f,d,D,hd,hs,g⟩⟩

theorem indexAllPairs_rate_restrict (h : r ∈ eventualRates (indexAllPairs X Y)) (i j : τ) :
    r ∈ eventualRates (indexPairRelation X Y i j) := by
  obtain ⟨hr,N,hN⟩ := h
  exact ⟨hr,N,fun n hn => indexAllPairs_restrict (hN n hn) i j⟩

private theorem indexOrder_rate_down {F : ℕ → ℕ → Prop} (hf : coveredByStable F)
    (h : b ∈ eventualRates F) (hr : 0 ≤ r) (hb : r ≤ b) : r ∈ eventualRates F := by
  obtain ⟨_,N,hN⟩ := h
  refine ⟨hr,N,fun n hn => ?_⟩
  obtain ⟨G,hg,hf',sub⟩ := hf.2 _ _ (hN n hn)
  exact sub _ _ (hg.down hf' (Nat.floor_mono (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n))))

variable [Fintype τ]

theorem indexAllPairs_floor_iff :
    EventuallyFloor (indexAllPairs X Y) r ↔
      ∀ i j, EventuallyFloor (indexPairRelation X Y i j) r := by
  constructor
  · rintro ⟨N,hN⟩ i j
    exact ⟨N,fun n hn => indexAllPairs_restrict (hN n hn) i j⟩
  · intro h
    choose N hN using fun e : τ × τ => h e.1 e.2
    refine ⟨Finset.univ.sup N,fun n hn => indexAllPairs_assemble fun i j => ?_⟩
    exact hN (i,j) n ((Finset.le_sup (f := N) (Finset.mem_univ (i,j))).trans hn)

variable [Nonempty τ]

theorem indexAllPairs_rates_iff :
    r ∈ eventualRates (indexAllPairs X Y) ↔
      ∀ i j, r ∈ eventualRates (indexPairRelation X Y i j) := by
  refine ⟨indexAllPairs_rate_restrict,fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty τ›
  exact ⟨(h i i).1,indexAllPairs_floor_iff.mpr fun a b => (h a b).2⟩

/-- A common real upper bound is already an upper bound for one pair. -/
theorem indexAllPairs_upper_iff (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    b ∈ upperBounds (eventualRates (indexAllPairs X Y)) ↔
      ∃ i j, b ∈ upperBounds (eventualRates (indexPairRelation X Y i j)) := by
  constructor
  · intro hb
    by_contra h
    have he (p : τ × τ) : ∃ s ∈ eventualRates (indexPairRelation X Y p.1 p.2), b < s := by
      by_contra! hn
      exact h ⟨p.1,p.2,fun _ hs => hn _ hs⟩
    choose s hs hgt using he
    obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
    apply (hgt p).not_ge
    apply hb
    exact indexAllPairs_rates_iff.mpr fun i j =>
      indexOrder_rate_down (indexPair_covered hx hy i j) (hs (i,j)) (hs p).1
        (hp (i,j) (Finset.mem_univ _))
  · rintro ⟨i,j,h⟩ _ hr
    exact h (indexAllPairs_rate_restrict hr i j)

theorem indexAllPairs_lub_pair (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (h : IsLUB (eventualRates (indexAllPairs X Y)) r) :
    ∃ i j, IsLUB (eventualRates (indexPairRelation X Y i j)) r := by
  obtain ⟨i,j,he⟩ := (indexAllPairs_upper_iff hx hy).mp h.1
  exact ⟨i,j,he,fun _ hb => h.2 ((indexAllPairs_upper_iff hx hy).mpr ⟨i,j,hb⟩)⟩

end QuantumCommon
