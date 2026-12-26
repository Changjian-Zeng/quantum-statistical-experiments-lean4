import LocalGroupAverage
import LocalBandOrder

noncomputable section
namespace GroupLocality
open Finset GroupSampling GroupDifference GroupWidth
open scoped InnerProductSpace

variable {m n p : ℕ} [NeZero m] [NeZero n] {D E : Type} [Fintype D] [Nonempty D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Fin m → Submodule ℂ E} {T : Fin n → Submodule ℂ E}
  (a b : D → Fin p) (U : D → Fin (m+1) → E) (V : D → Fin (n+1) → E)
  {c d N ε : ℝ} {w : D → ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem profile_locality (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (s : ∀ j, 0 < R 0 j)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (he : 0 < ε) (hp : ε*d ≤ p)
    {t : ℝ} (ht : 0 < t)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (t+(i.val+(j.val:ℝ))/N))))
    (u : ∀ z, Contracting (segment m (a z)) (U z)) (v : ∀ z, Contracting (segment n (b z)) (V z))
    (su : ∀ z i, U z (segment m (a z) i) ∈ S i) (sv : ∀ z j, V z (segment n (b z) j) ∈ T j)
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage (fun z => segment m (a z)) (fun z => segment n (b z)) U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage (fun z => segment m (a z)) (fun z => segment n (b z))
      U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z => segment m (a z)) (fun z => segment n (b z)) R r
    min 1 (c*d*Real.sqrt t) / 2 ≤ 1-r ∧ (K : ℝ) ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) ∧
      LocalRealizes S T X r r K := by
  have bounds := profile_groups a b U V mix l s hc hd hn he hp ht profile u v hw tot nz e
  refine ⟨bounds.1,bounds.2.1,local_difference (fun z => segment m (a z))
    (fun z => segment n (b z)) U V mix l s (le_max_right _ _) u v su sv hw tot ?_⟩
  intro i j
  rw [mul_comm]
  exact (div_eq_iff (nz i j)).mp (e i j)

end GroupLocality
