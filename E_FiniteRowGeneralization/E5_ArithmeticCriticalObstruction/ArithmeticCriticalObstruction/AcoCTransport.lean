import AcoCuts

namespace ArithmeticCriticalObstruction
open Finset

variable {A B : Type} [Fintype A] [Fintype B]

theorem cut_balance (s : Finset A) (t : Finset B) (f : A → ℕ) (g : B → ℕ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (he : ∑ i ∈ s, p i = ∑ j ∈ t, q j) {i : A} (hi : i ∈ s) :
    ∑ j ∈ t, cutLen (prior s (key f) p i) (prior s (key f) p i+p i)
      (prior t (key g) q j) (prior t (key g) q j+q j) = p i := by
  have h1 : 0 ≤ prior s (key f) p i := sum_nonneg fun j _ => hp j
  have h2 : prior s (key f) p i+p i ≤ ∑ j ∈ t, q j := by
    rw [← he,prior_le (key_inj f) hi]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)
  rw [cut_sum _ (key_inj g) _ _ hq h1 (le_add_of_nonneg_right (hp i)) h2,
    add_sub_cancel_left]

theorem cut_zero {a b c d : ℝ} (h : b ≤ c) : cutLen a b c d = 0 :=
  max_eq_left (sub_nonpos.mpr ((min_le_left b d).trans (h.trans (le_max_right a c))))

theorem cut_order (s : Finset A) (t : Finset B) (f : A → ℕ) (g : B → ℕ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (he : ∑ i ∈ s, p i = ∑ j ∈ t, q j)
    (hd : ∀ l : ℕ, 0 < l → (∑ j ∈ t with l ≤ g j, q j) ≤ ∑ i ∈ s with l ≤ f i, p i)
    {i : A} {j : B} (hi : i ∈ s) (h : f i < g j) :
    cutLen (prior s (key f) p i) (prior s (key f) p i+p i)
      (prior t (key g) q j) (prior t (key g) q j+q j) = 0 := by
  apply cut_zero
  rw [prior_le (key_inj f) hi]
  have hd' : (∑ a ∈ s with ¬ g j ≤ f a, p a) ≤ ∑ b ∈ t with ¬ g j ≤ g b, q b := by
    have ha := sum_filter_add_sum_filter_not s (fun a => g j ≤ f a) p
    have hb := sum_filter_add_sum_filter_not t (fun b => g j ≤ g b) q
    linarith only [ha,hb,he,hd (g j) ((Nat.zero_le _).trans_lt h)]
  refine le_trans ?_ (hd'.trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hp a)
    intro a ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,fun h' => (key_lt (h.trans_le h')).not_ge hk⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => hq b)
    intro b hb
    obtain ⟨hb,hk⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,key_lt (lt_of_not_ge hk)⟩

end ArithmeticCriticalObstruction
