import Tables

noncomputable section
namespace UnitSteps
open Set
variable {f v : ℝ → ℝ} {x a b : ℝ}

theorem unit_step (df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, a ≤ v t) : a ≤ f 1 - f 0 := by
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope f v zero_lt_one
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => df s (Ioo_subset_Icc_self hs))
  simpa only [sub_zero, div_one, one_mul] using
    (lo t (Ioo_subset_Icc_self ht)).trans_eq ht'

theorem cell_bounds (df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t)
    (pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, v t ≤ b * f t) (hb : 0 ≤ b)
    (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ f 1 ∧ f 1 - f x ≤ b * f 1 := by
  have h1 := pos 1 ⟨zero_le_one, le_rfl⟩
  have step (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (lt : s < 1) :
      ∃ t ∈ Icc (0:ℝ) 1, f 1 - f s = v t * (1-s) := by
    have sub : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hs.1
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope f v lt
      (fun u hu => (df u (sub hu)).continuousAt.continuousWithinAt)
      (fun u hu => df u (sub (Ioo_subset_Icc_self hu)))
    exact ⟨t, sub (Ioo_subset_Icc_self ht), (eq_div_iff (sub_pos.mpr lt).ne').mp ht' |>.symm⟩
  have mono (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f s ≤ f 1 := by
    rcases hs.2.eq_or_lt with rfl|lt
    · exact le_rfl
    obtain ⟨t, ht, eq⟩ := step s hs lt
    exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (lo t ht) (sub_nonneg.mpr hs.2) :
      0 ≤ f 1 - f s)
  refine ⟨mono x hx, ?_⟩
  rcases hx.2.eq_or_lt with rfl|lt
  · rw [sub_self]
    exact mul_nonneg hb h1.le
  obtain ⟨t, ht, eq⟩ := step x hx lt
  rw [eq]
  exact (mul_le_of_le_one_right (lo t ht) (sub_le_self _ hx.1)).trans
    ((hi t ht).trans (mul_le_mul_of_nonneg_left (mono t ht) hb))

variable {R X Y Z : ℝ → ℝ → ℝ}

theorem square_step
    (dx : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun t => R t y) (X x y) x)
    (dz : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt (X x) (Z x y) y)
    (lo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, a ≤ Z x y) :
    a ≤ R 1 1 - R 0 1 - R 1 0 + R 0 0 := by
  have h := unit_step (f := fun x => R x 1 - R x 0) (v := fun x => X x 1 - X x 0)
    (fun x hx => (dx x hx 1 ⟨zero_le_one, le_rfl⟩).sub (dx x hx 0 ⟨le_rfl, zero_le_one⟩))
    (fun x hx => unit_step (dz x hx) (lo x hx))
  linarith

end UnitSteps
