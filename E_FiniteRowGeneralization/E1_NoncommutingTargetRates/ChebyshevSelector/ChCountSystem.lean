import ChCountColumns

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D : Type} [DecidableEq D] [Fintype D] {d m K L g : ℕ}
  {c : ℕ → ℝ[X]} {w : ℕ → ℕ → ℝ[X]} {b r : ℝ}

abbrev CountBlock (D : Type) [Fintype D] (K : ℕ) := ↥((univ : Finset D).powersetCard K)

structure CountSystem (D : Type) [DecidableEq D] [Fintype D] (m K L g d : ℕ)
    (c : ℕ → ℝ[X]) (b r : ℝ) where
  size : Fintype.card D = m
  w : ℕ → ℕ → ℝ[X]
  family : CountFamily m K L g c w
  cols : ∀ J : CountBlock D K, CountColumns J.val (countPairs J.val L g) b
    (exp (-r * K / 8)) (fun x => w x.1.card x.2.card) (K+(K+d))

theorem count_system (h : Selector m K L c) (hK : 0 < K) (hm : 2*K ≤ m) (hg : L+g ≤ K)
    (hD : Fintype.card D = m) (hb : b ≤ K) (hr : r ≤ 1)
    (hd : ∀ s < L, (c s).natDegree ≤ d) :
    Nonempty (CountSystem D m K L g d c b r) := by
  obtain ⟨w,hw⟩ := count_family h hK hm hg
  exact ⟨hD,w,hw,fun J => Classical.choice
    (hw.columns (mem_powersetCard.mp J.property).2 hD hb hr hd)⟩

theorem count_block_sum {V : Type*} [AddCommMonoid V] (U : Finset D) (K : ℕ)
    (F : Finset D → V) :
    (∑ J : CountBlock D K, if J.val ⊆ U then F J.val else 0) =
      ∑ J ∈ U.powersetCard K, F J := by
  let s := (univ : Finset D).powersetCard K
  have he : (s.filter fun J => J ⊆ U) = U.powersetCard K := by
    ext J
    simp only [s,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  rw [← he,sum_filter]
  exact (sum_subtype s (fun _ => Iff.rfl) (fun J => if J ⊆ U then F J else 0)).symm

theorem CountSystem.balance (h : CountSystem D m K L g d c b r) (U : Finset D)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Finset D × Finset D → V) (E : V) :
    ((∑ s ∈ range (L+1), ∑ _S ∈ U.powersetCard s,
        ((SelectP m K).eval (U.card:ℝ) * (c s).eval (U.card:ℝ)) • E) +
      ∑ x ∈ countPairs univ L g, if x.1 ∪ x.2 ⊆ U then
        ((SelectP m K).eval (U.card:ℝ) * (c x.1.card).eval (U.card:ℝ)) • A x else 0) +
      (m.choose K : ℝ)⁻¹ •
        (∑ J : CountBlock D K, ∑ i, ∑ j, ((h.cols J).col i j U)^2 •
          CountEffect (countPairs J.val L g) b (exp (-r * K / 8)) E A i) = E := by
  simp_rw [CountColumns.mix]
  rw [count_block_sum U K (fun J => CountMix (countPairs J L g) b (exp (-r * K / 8))
    U.card (fun x => h.w x.1.card x.2.card) E A)]
  exact h.family.balance (card_univ.trans h.size) (subset_univ U) b r A E

theorem CountSystem.effects (h : CountSystem D m K L g d c b r)
    {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    (A : Finset D × Finset D → V) (ha : ∀ x ∈ countPairs univ L g, IsSelfAdjoint (A x))
    (hn : ∀ x ∈ countPairs univ L g, ‖A x‖ ≤ exp b) (hr : 0 ≤ r)
    (J : CountBlock D K) (i : CountIndex (countPairs J.val L g)) :
    let η := exp (-r * K / 8)
    let T := CountEffect (countPairs J.val L g) b η (1:V) A i
    0 ≤ T ∧ ‖T - 1‖ ≤ η ∧ (∀ j, Low (K+(K+d)) ((h.cols J).col i j)) := by
  have hs : countPairs J.val L g ⊆ countPairs univ L g := by
    rw [count_filter (subset_univ J.val)]
    exact filter_subset _ _
  obtain ⟨hp,he⟩ := count_index_effect _ A (fun x hx => ha x (hs hx))
    (fun x hx => hn x (hs hx)) hr K i
  exact ⟨hp,he,(h.cols J).low i⟩

end ChebyshevSelector
