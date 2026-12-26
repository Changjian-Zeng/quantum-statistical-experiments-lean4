import SegmentWindow
import GroupLocality

noncomputable section
namespace SegmentSupport

open Finset GroupSampling GroupDifference GroupWidth SegmentProjection GroupLocality
open scoped InnerProductSpace

variable {m n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def band (p : ℕ) (e : ℤ → E) (i : Fin m) : Submodule ℂ E :=
  Submodule.span ℂ (e '' {x : ℤ | |x - (i.val : ℤ)| < (p : ℤ)})

theorem in_band (e : ℤ → E) (a : Fin p) (i : Fin m) :
    block e a (segment m a i) ∈ band p e i :=
  block_mem (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)

def weighted (p : ℕ) (e : ℤ → E) (i : Fin m) : E :=
  ∑ x ∈ Ioo ((i.val : ℤ) - p) ((i.val : ℤ) + p), kernel p i x • e x

variable [NeZero m] [NeZero n] [NeZero p] [FiniteDimensional ℂ E]
  {e f : ℤ → E} {c d N t ε : ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem projected_support (he : Standard m p e) (hf : Standard n p f)
    (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (ha : 0 < ε) (hp : ε*d ≤ p) (ht : 0 < t)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (t+(i.val+(j.val:ℝ))/N))))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪weighted p e i, weighted p f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted p e i, weighted p f j⟫_ℂ = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z : Fin p × Fin p => segment m z.1) (fun z => segment n z.2) R r
    min 1 (c*d*Real.sqrt t) / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧
      LocalRealizes (band p e) (band p f) X r r K := by
  refine profile_locality (D := Fin p × Fin p) Prod.fst Prod.snd
    (fun z => block e z.1) (fun z => block f z.2) mix l s hc hd hn ha hp ht profile
    (fun z => block_contracting he z.1) (fun z => block_contracting hf z.2)
    (fun z i => in_band e z.1 i) (fun z j => in_band f z.2 j) mass_nonneg mass_total ?_ ?_
  · intro i j
    rw [mean_inner, triangle_mean, triangle_mean]
    exact nz i j
  · intro i j
    rw [mean_inner, triangle_mean, triangle_mean]
    exact quo i j

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder

theorem simultaneous (he : Standard m p e) (hf : Standard n p f)
    (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (ha : 0 < ε) (hp : ε*d ≤ p) (ht : 0 < t)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (t+(i.val+(j.val:ℝ))/N))))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪weighted p e i, weighted p f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted p e i, weighted p f j⟫_ℂ = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z : Fin p × Fin p => segment m z.1) (fun z => segment n z.2) R r
    min 1 (c*d*Real.sqrt t) / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧
      ∃ (L : ℕ) (A : Fin L → Fin m → E) (B : Fin L → Fin n → E),
        SideBound A r ∧ SideBound B r ∧
        (∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) ∧ (∀ a, imageWidth (A a) (B a) ≤ K) ∧
        (∀ a i, A a i ∈ band p e i) ∧ (∀ a j, B a j ∈ band p f j) ∧
        (∀ i, (∑ a, rankOne ℂ (A a i) (A a i)) ≤ (band p e i).starProjection) ∧
        (∀ j, (∑ a, rankOne ℂ (B a j) (B a j)) ≤ (band p f j).starProjection) := by
  obtain ⟨gap, bound, loc⟩ := projected_support he hf mix l s hc hd hn ha hp ht profile nz quo
  have hr : max (1/2) (R 0 0) ≤ 1 := by
    have z : 0 ≤ min 1 (c*d*Real.sqrt t) / 2 := by positivity
    exact sub_nonneg.mp (z.trans gap)
  exact ⟨gap, bound, loc.band_order hr hr⟩

end SegmentSupport
