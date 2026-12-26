import AnchorFixedCancelReuse

noncomputable section

open Filter
open scoped NNReal

namespace AnchorRates

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]
  {R : B → B → Prop} {u : ℝ → B} {x y z w : B}
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {f : B →+* A}

theorem SourceOrder.product (h : SourceOrder R u)
    (hx : R x y) (hz : R z w) : R (x*z) (y*w) := by
  have t := h.mul hz y
  rw [mul_comm z, mul_comm w] at t
  exact h.trans (h.mul hx z) t

theorem SourceOrder.box_mul (h : SourceOrder R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) : SourceBox R u (x*y) := by
  obtain ⟨a, b, ax, xb⟩ := hx
  obtain ⟨c, d, cy, yd⟩ := hy
  exact ⟨a+c, b+d, by rw [h.shift]; exact h.product ax cy,
    by rw [h.shift]; exact h.product xb yd⟩

theorem SourceOrder.box_unit (h : SourceOrder R u) (r : ℝ) :
    SourceBox R u (u r) :=
  ⟨r, r, h.refl _, h.refl _⟩

theorem SourceOrder.box_pow (h : SourceOrder R u)
    (hx : SourceBox R u x) (n : ℕ) : SourceBox R u (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← h.zero]; exact h.box_unit 0
  | succ n ih => rw [pow_succ]; exact h.box_mul ih hx

theorem SourceOrder.common (h : SourceOrder R u)
    (kernel : ∀ a b : B, f a = f b → ∃ z, a+z = b+z)
    (sub : K ⊆ sourceCone ν f R) (hv : ∃ v ∈ K, v.val = f y - f x) :
    ∃ z : B, R (x+z) (y+z) := by
  obtain ⟨v, kv, ev⟩ := hv
  obtain ⟨a, b, hab, e⟩ := sub kv
  have eq : f (x+b) = f (y+a) := by
    rw [ev] at e
    rw [map_add, map_add]
    linear_combination -e
  obtain ⟨z, hz⟩ := kernel _ _ eq
  refine ⟨a+z, ?_⟩
  rw [← add_assoc, ← add_assoc, ← hz]
  exact h.add (h.add (h.refl x) hab) (h.refl z)

theorem SourceOrder.from_cone (h : SourceOrder R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y)
    (norm : ∀ z : B, z ≠ 0 → ∃ c : ℝ≥0, 0 < c ∧ SourceBox R u (c • z))
    (kernel : ∀ a b : B, f a = f b → ∃ z, a+z = b+z)
    (sub : K ⊆ sourceCone ν f R) (hv : ∃ v ∈ K, v.val = f y - f x)
    {t : ℝ} (ht : 0 < t) : R x (u t * y) := by
  obtain ⟨_, p⟩ := h.common kernel sub hv
  exact h.cancel hx hy norm p ht

theorem SourceOrder.powers (h : SourceOrder R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y)
    (norm : ∀ z : B, z ≠ 0 → ∃ c : ℝ≥0, 0 < c ∧ SourceBox R u (c • z))
    (kernel : ∀ a b : B, f a = f b → ∃ z, a+z = b+z)
    (sub : K ⊆ sourceCone ν f R) {d t : ℝ}
    (p : ∀ᶠ n : ℕ in atTop, ∃ v ∈ K, v.val = f (u ((n:ℝ)*d)) * (f y)^n - (f x)^n)
    (lt : d < t) : ∀ᶠ n : ℕ in atTop, R (x ^ n) (u ((n : ℝ) * t) * y ^ n) := by
  filter_upwards [eventually_gt_atTop 0, p] with n hn hv
  have lt' : 0 < (n:ℝ) * (t-d) := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr lt)
  have gap : ∃ v ∈ K, v.val = f (u ((n:ℝ)*d) * y^n) - f (x^n) := by
    simpa only [map_mul, map_pow] using hv
  have r := h.from_cone (h.box_pow hx n) (h.box_mul (h.box_unit _) (h.box_pow hy n))
    norm kernel sub gap lt'
  rw [← mul_assoc, ← h.shift, show (n:ℝ)*(t-d) + n*d = n*t by ring] at r
  exact r

end AnchorRates

#print axioms AnchorRates.SourceOrder.product
#print axioms AnchorRates.SourceOrder.box_mul
#print axioms AnchorRates.SourceOrder.box_unit
#print axioms AnchorRates.SourceOrder.box_pow
#print axioms AnchorRates.SourceOrder.common
#print axioms AnchorRates.SourceOrder.from_cone
#print axioms AnchorRates.SourceOrder.powers

