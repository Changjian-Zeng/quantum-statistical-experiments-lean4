import SegmentNorm
import SegmentTriangle

noncomputable section
namespace SegmentProjection
open Finset GroupSampling GroupDifference GroupWidth
open scoped InnerProductSpace

variable {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e f : ℤ → E} {c d N t ε : ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem projected_groups (he : Standard m p e) (hf : Standard n p f)
    (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (ha : 0 < ε) (hp : ε*d ≤ p) (ht : 0 < t)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (t+(i.val+(j.val:ℝ))/N))))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪mean p e i,mean p f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪mean p e i,mean p f j⟫_ℂ = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z : Fin p × Fin p => segment m z.1) (fun z => segment n z.2) R r
    min 1 (c*d*Real.sqrt t) / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧
      Realizes E X r r K := by
  refine profile_groups (D := Fin p × Fin p) Prod.fst Prod.snd
    (fun z => block e z.1) (fun z => block f z.2) mix l s hc hd hn ha hp ht profile
    (fun z => block_contracting he z.1) (fun z => block_contracting hf z.2)
    mass_nonneg mass_total ?_ ?_
  · intro i j
    rw [mean_inner]
    exact nz i j
  · intro i j
    rw [mean_inner]
    exact quo i j

end SegmentProjection
