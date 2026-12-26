import MixtureScale.Range
import MixtureScale.Exponential
import MixtureScale.Utility

namespace MixtureScale

open Real

variable {S : Set ℝ} {M : ℝ → ℝ → ℝ → ℝ}

def LinearRule (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) :=
  ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S, M p x y = (1-p)*x+p*y

def ExpRule (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) (c : ℝ) :=
  ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S,
    exp (c*M p x y) = (1-p)*exp (c*x)+p*exp (c*y)

theorem affine_shift (h : Laws S M) (f : FullScale S M) {W : ℝ → ℝ}
    (w0 : W 0 = 0) (w1 : W 1 = 1)
    (aff : ∀ p ∈ I, ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y →
      W (M p x y) = (1-p)*W x + p*W y)
    (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (ha : 0 ≤ a) :
    W (x+a) = W a + W x * (W (1+a)-W a) := by
  let n := max 1 x
  have hn : 1 ≤ n := le_max_left _ _
  have n0 := zero_le_one.trans hn
  have coord (z : ℝ) (hz : 0 ≤ z) (zn : z ≤ n) :
      ∃ p : ℝ, W z = p*W n ∧ W (z+a) = W a + p*(W (n+a)-W a) := by
    obtain ⟨p,hp,e⟩ := f.2.2 n hn z hz zn
    have v := aff p hp 0 le_rfl n n0
    have u := aff p hp (0+a) (add_nonneg le_rfl ha) (n+a) (add_nonneg n0 ha)
    rw [e,w0,mul_zero,zero_add] at v
    rw [h.shift _ hp _ h.zero _ (f.1 _ n0) _ (f.1 _ ha),e,zero_add] at u
    exact ⟨p,v,by rw [u]; ring⟩
  obtain ⟨p,l,r⟩ := coord x hx (le_max_right _ _)
  obtain ⟨q,l',r'⟩ := coord 1 zero_le_one hn
  rw [w1] at l'
  rw [l,r,r']
  linear_combination p * (W (n+a) - W a) * l'

/-- The non-extremal case has a single scale for every pair of endpoint values. -/
theorem linear_or_exp (h : Laws S M) (f : FullScale S M) :
    LinearRule S M ∨ ∃ c : ℝ, c ≠ 0 ∧ ExpRule S M c := by
  obtain ⟨W,w0,w1,inc,aff⟩ := utility h f.1 f.2.1 f.2.2
  rcases exponential w0 w1 inc (affine_shift h f w0 w1 aff) with id|⟨c,hc,eq⟩
  · left
    intro p hp x hx y hy
    have u := aff p hp _ (h.nonneg x hx) _ (h.nonneg y hy)
    rwa [id _ (h.nonneg _ (h.mem p hp x hx y hy)), id _ (h.nonneg _ hx),
      id _ (h.nonneg _ hy)] at u
  refine .inr ⟨c,hc,?_⟩
  intro p hp x hx y hy
  rw [← eq _ (h.nonneg _ (h.mem p hp x hx y hy)), ← eq _ (h.nonneg _ hx),
    ← eq _ (h.nonneg _ hy),aff p hp _ (h.nonneg x hx) _ (h.nonneg y hy)]
  ring

theorem representation (h : Laws S M) :
    MinRule S M ∨ MaxRule S M ∨
      (S = Set.Ici 0 ∧ (LinearRule S M ∨ ∃ c : ℝ, c ≠ 0 ∧ ExpRule S M c)) := by
  rcases h.cases_scale with l|r|f
  · exact .inl l
  · exact .inr (.inl r)
  exact .inr (.inr ⟨Set.Subset.antisymm (fun x hx => h.nonneg x hx)
    (fun x hx => f.1 x hx), linear_or_exp h f⟩)

end MixtureScale
