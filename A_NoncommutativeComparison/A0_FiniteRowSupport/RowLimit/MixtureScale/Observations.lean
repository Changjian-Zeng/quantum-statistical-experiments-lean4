import MixtureScale.Base

namespace MixtureScale

set_option maxHeartbeats 1200000

structure Readings {A : Type*} (f : A → ℝ) (blend : ℝ → A → A → A)
    (tensor : A → A → A) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  zero : ∃ x, f x = 0
  one : ∃ x, f x = 1
  add : ∀ x z, f (tensor x z) = f x + f z
  left : ∀ x y, f (blend 0 x y) = f x
  right : ∀ x y, f (blend 1 x y) = f y
  same : ∀ p ∈ I, ∀ x, f (blend p x x) = f x
  symm : ∀ p ∈ I, ∀ x y, f (blend p x y) = f (blend (1-p) y x)
  segment : ∀ p ∈ I, ∀ q ∈ I, ∀ r ∈ I, ∀ x y,
    f (blend p (blend q x y) (blend r x y)) = f (blend ((1-p)*q + p*r) x y)
  shift : ∀ p ∈ I, ∀ x y z,
    f (blend p (tensor x z) (tensor y z)) = f (tensor (blend p x y) z)
  mono : ∀ p ∈ J, ∀ x y z, f y ≤ f z → f (blend p x y) ≤ f (blend p x z)

variable {A : Type*} {f : A → ℝ} {blend : ℝ → A → A → A} {tensor : A → A → A}

theorem obs_mono (r : Readings f blend tensor) {p : ℝ} (hp : p ∈ I)
    (x y z : A) (hyz : f y ≤ f z) : f (blend p x y) ≤ f (blend p x z) := by
  rcases hp.1.eq_or_lt with e|lo
  · rw [← e,r.left,r.left]
  rcases hp.2.eq_or_lt with e|hi
  · rw [e,r.right,r.right]
    exact hyz
  exact r.mono p ⟨lo,hi⟩ x y z hyz

theorem obs_congr (r : Readings f blend tensor) {p : ℝ} (hp : p ∈ I) {x y s t : A}
    (hx : f x = f s) (hy : f y = f t) : f (blend p x y) = f (blend p s t) := by
  have hq : 1-p ∈ I := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  have e : f (blend p x y) = f (blend p x t) :=
    le_antisymm (obs_mono r hp x y t hy.le) (obs_mono r hp x t y hy.ge)
  rw [e,r.symm p hp x t,r.symm p hp s t]
  exact le_antisymm (obs_mono r hq t x s hx.le) (obs_mono r hq t s x hx.ge)

theorem readings (r : Readings f blend tensor) :
    ∃ M : ℝ → ℝ → ℝ → ℝ, Laws (Set.range f) M ∧
      ∀ p ∈ I, ∀ x y, M p (f x) (f y) = f (blend p x y) := by
  classical
  let g := fun z : ℝ => if h : ∃ x, f x = z then h.choose else r.zero.choose
  have e (x : A) : f (g (f x)) = f x := by
    have h : ∃ y, f y = f x := ⟨x,rfl⟩
    simpa only [g,dite_eq_left h] using h.choose_spec
  let M := fun p x y => f (blend p (g x) (g y))
  have compat (p : ℝ) (hp : p ∈ I) (x y : A) : M p (f x) (f y) = f (blend p x y) :=
    obs_congr r hp (e x) (e y)
  refine ⟨M,⟨?_,r.zero,r.one,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,compat⟩
  · rintro _ ⟨x,rfl⟩
    exact r.nonneg x
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨tensor x y,r.add x y⟩
  · intro p _ x _ y _
    exact ⟨blend p (g x) (g y),rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (compat 0 ⟨le_rfl,zero_le_one⟩ x y).trans (r.left _ _)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (compat 1 ⟨zero_le_one,le_rfl⟩ x y).trans (r.right _ _)
  · rintro p hp _ ⟨x,rfl⟩
    exact (compat p hp x x).trans (r.same p hp x)
  · intro p hp x _ y _
    exact r.symm p hp (g x) (g y)
  · rintro p hp q hq s hs _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have h₁ := sub_nonneg.mpr hp.2
    have hc : (1-p)*q + p*s ∈ I := by
      refine ⟨add_nonneg (mul_nonneg h₁ hq.1) (mul_nonneg hp.1 hs.1),?_⟩
      linarith [mul_le_of_le_one_right h₁ hq.2,mul_le_of_le_one_right hp.1 hs.2]
    rw [compat q hq,compat s hs,compat p hp,compat _ hc,r.segment p hp q hq s hs]
  · rintro p hp _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    rw [← r.add,← r.add,compat p hp,compat p hp,r.shift p hp,r.add]
  · rintro p hp _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ hyz
    rw [compat p hp,compat p hp]
    exact obs_mono r hp x y z hyz

end MixtureScale
