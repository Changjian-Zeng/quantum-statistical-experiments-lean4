import QuantumCommon.AltSep

noncomputable section
open Set
namespace QuantumCommon

variable {E J : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  {K : Set E} {f : E → ℝ} {g : J → E → ℝ}

/-- The multipliers for equality constraints are differences of the two
    nonnegative multipliers for the opposite inequalities. -/
theorem finite_affine_equality_separation [Fintype J]
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : Continuous f)
    (ha : ∀ x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y)
    (hg : ∀ j, Continuous (g j))
    (hb : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g j (a • x + b • y) = a * g j x + b * g j y)
    (hn : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j, g j x = 0) :
    ∃ (a : ℝ) (w : J → ℝ), 0 ≤ a ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, a * f x + ∑ j, w j * g j x ≤ -ε := by
  let F : Option (J ⊕ J) → E → ℝ
    | none => f
    | some (.inl j) => g j
    | some (.inr j) => fun x => -g j x
  have hC : ∀ i, Continuous (F i) := by
    rintro (_ | (j | j))
    · exact hf
    · exact hg j
    · exact (hg j).neg
  have hA : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      F i (a • x + b • y) = a * F i x + b * F i y := by
    rintro (_ | (j | j))
    · exact ha
    · exact hb j
    · intro x y a b h₁ h₂ h₃
      simp only [F, hb j x y a b h₁ h₂ h₃, mul_neg, neg_add]
  have hN : ¬ ∃ x ∈ K, ∀ i, 0 ≤ F i x := by
    rintro ⟨x, hx, h⟩
    refine hn ⟨x, hx, h none, fun j => le_antisymm ?_ (h (some (.inl j)))⟩
    exact neg_nonneg.mp (h (some (.inr j)))
  obtain ⟨v, hv', ε, hε, h⟩ := finite_affine_separation hc hv hC hA hN
  refine ⟨v none, fun j => v (some (.inl j)) - v (some (.inr j)), hv' none, ε, hε, ?_⟩
  intro x hx
  simpa only [Fintype.sum_option, Fintype.sum_sum_type, F, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, add_mul, neg_mul, Finset.sum_add_distrib] using h x hx

/-- Arbitrarily many affine equations require only finitely many signed
    multipliers to certify strict infeasibility on a compact convex set. -/
theorem compact_affine_equality_separation
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : Continuous f)
    (ha : ∀ x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y)
    (hg : ∀ j, Continuous (g j))
    (hb : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g j (a • x + b • y) = a * g j x + b * g j y)
    (hn : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j, g j x = 0) :
    ∃ (a : ℝ) (s : Finset J) (w : J → ℝ), 0 ≤ a ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, a * f x + ∑ j ∈ s, w j * g j x ≤ -ε := by
  classical
  let U (j : J) := {x | g j x ≠ 0}
  have hcov : K ∩ {x | 0 ≤ f x} ⊆ ⋃ j, U j := by
    rintro x ⟨hx, hx'⟩
    by_contra h
    exact hn ⟨x, hx, hx', fun j => by
      by_contra hj
      exact h (mem_iUnion.mpr ⟨j, hj⟩)⟩
  obtain ⟨s, hs⟩ := (hc.inter_right (isClosed_le continuous_const hf)).elim_finite_subcover
    U (fun j => isOpen_ne_fun (hg j) continuous_const) hcov
  have hn' : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j : s, g j x = 0 := by
    rintro ⟨x, hx, hx', h⟩
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hs ⟨hx, hx'⟩)
    exact hj' (h ⟨j, hj⟩)
  obtain ⟨a, w, h₀, ε, hε, h⟩ := finite_affine_equality_separation (g := fun j : s => g j)
    hc hv hf ha (fun j => hg j) (fun j => hb j) hn'
  let W (j : J) := if hj : j ∈ s then w ⟨j, hj⟩ else 0
  refine ⟨a, s, W, h₀, ε, hε, ?_⟩
  intro x hx
  rw [← Finset.sum_coe_sort s (fun j => W j * g j x)]
  simpa only [W, dite_eq_left (Subtype.property _)] using h x hx

end QuantumCommon

