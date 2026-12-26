import Totals

noncomputable section
namespace GroupWidth
open Finset GroupSampling GroupDifference
open scoped InnerProductSpace

variable {m n p : ℕ} [NeZero m] [NeZero n] {D E : Type} [Fintype D] [Nonempty D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (a b : D → Fin p) (U : D → Fin (m+1) → E) (V : D → Fin (n+1) → E)
  {c d N x ε : ℝ} {w : D → ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem window_groups (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (he : 0 < ε) (hp : ε*d ≤ p)
    (hx : 0 < x) (cap : R 0 0 ≤ Real.exp (-x))
    (row : ∀ i, R i 0 ≤ Real.exp (-(c*d*Real.sqrt (i.val/N))))
    (col : ∀ j, R 0 j ≤ Real.exp (-(c*d*Real.sqrt (j.val/N))))
    (u : ∀ z, Contracting (segment m (a z)) (U z)) (v : ∀ z, Contracting (segment n (b z)) (V z))
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage (fun z => segment m (a z)) (fun z => segment n (b z)) U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage (fun z => segment m (a z)) (fun z => segment n (b z))
      U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z => segment m (a z)) (fun z => segment n (b z)) R r
    min 1 x / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧ Realizes E X r r K := by
  have q := exp_groups (fun z => segment m (a z)) (fun z => segment n (b z)) U V
    mix l s hx cap u v hw tot nz e
  exact ⟨q.1,corner_estimate a b mix (le_max_left _ _) (le_max_right _ _) hc hd hn he hp row col,q.2⟩

theorem profile_groups (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (he : 0 < ε) (hp : ε*d ≤ p)
    {t : ℝ} (ht : 0 < t)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (t+(i.val+(j.val:ℝ))/N))))
    (u : ∀ z, Contracting (segment m (a z)) (U z)) (v : ∀ z, Contracting (segment n (b z)) (V z))
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage (fun z => segment m (a z)) (fun z => segment n (b z)) U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage (fun z => segment m (a z)) (fun z => segment n (b z))
      U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z => segment m (a z)) (fun z => segment n (b z)) R r
    min 1 (c*d*Real.sqrt t) / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧
      Realizes E X r r K := by
  have fall (y : ℝ) : Real.exp (-(c*d*Real.sqrt (t+y))) ≤ Real.exp (-(c*d*Real.sqrt y)) := by
    gcongr
    linarith
  refine window_groups a b U V mix l s hc hd hn he hp (by positivity) ?_ ?_ ?_ u v hw tot nz e
  · simpa using profile 0 0
  · intro i
    exact le_trans (by simpa using profile i 0) (fall _)
  · intro j
    exact le_trans (by simpa using profile 0 j) (fall _)

end GroupWidth
