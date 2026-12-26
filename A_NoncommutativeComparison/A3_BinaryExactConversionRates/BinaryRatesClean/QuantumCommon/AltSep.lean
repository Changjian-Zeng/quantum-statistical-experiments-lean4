import SmallWindows

noncomputable section
open Set
namespace QuantumCommon

variable {E I : Type} [TopologicalSpace E] {K : Set E} {f : I → E → ℝ}

/-- Finitely many strict failures cover the compact set. -/
theorem compact_finite_failure (hc : IsCompact K) (hf : ∀ i, Continuous (f i))
    (hn : ¬ ∃ x ∈ K, ∀ i, 0 ≤ f i x) :
    ∃ S : Finset I, ¬ ∃ x ∈ K, ∀ i ∈ S, 0 ≤ f i x := by
  let U (i : I) := {x | f i x < 0}
  have hcov : K ⊆ ⋃ i, U i := by
    intro x hx
    by_contra h
    exact hn ⟨x, hx, fun i => le_of_not_gt fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)⟩
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover U
    (fun i => isOpen_lt (hf i) continuous_const) hcov
  refine ⟨S, ?_⟩
  rintro ⟨x, hx, h⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hS hx)
  exact (h i hi).not_gt hi'

variable [AddCommGroup E] [Module ℝ E]

/-- A strict separating functional for the evaluation image has nonnegative
    coordinates, since it is bounded below on the entire positive orthant. -/
theorem finite_affine_separation [Fintype I] (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ K, ∀ i, 0 ≤ f i x) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, (∑ i, w i * f i x) ≤ -ε := by
  classical
  let F (x : E) (i : I) := f i x
  have hC : IsCompact (F '' K) := hc.image (continuous_pi hf)
  have hV : Convex ℝ (F '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b h₁ h₂ h₃
    refine ⟨_, hv hx hy h₁ h₂ h₃, ?_⟩
    funext i
    exact ha i x y a b h₁ h₂ h₃
  have hD : Disjoint (F '' K) (Ici 0) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact hn ⟨x, hx, h⟩
  obtain ⟨L, u, v, hu, huv, hv'⟩ :=
    geometric_hahn_banach_compact_closed hV hC (convex_Ici _) isClosed_Ici hD
  have hv0 : v < 0 := by simpa using hv' 0 (mem_Ici.mpr le_rfl)
  let e (i j : I) : ℝ := if i = j then 1 else 0
  have hpos (i : I) : 0 ≤ L (e i) := by
    by_contra! hi
    let t := v / L (e i)
    have ht : 0 ≤ t := (div_pos_of_neg_of_neg hv0 hi).le
    have he : t • e i ∈ Ici 0 := by
      intro j
      change 0 ≤ t * e i j
      exact mul_nonneg ht (by unfold e; split <;> simp)
    have h := hv' _ he
    rw [map_smul, smul_eq_mul, show t * L (e i) = v from div_mul_cancel₀ _ hi.ne] at h
    exact lt_irrefl _ h
  refine ⟨fun i => L (e i), hpos, -u, neg_pos.mpr (huv.trans hv0), ?_⟩
  intro x hx
  have he : (∑ i, f i x • e i) = F x := by
    funext j
    simp [Finset.sum_apply, e, F]
  have h := hu (F x) (mem_image_of_mem _ hx)
  rw [← he, map_sum] at h
  simp only [map_smul, smul_eq_mul, mul_comm (f _ x)] at h
  rw [neg_neg]
  exact h.le

/-- A certificate on a prescribed finite subsystem, extended by zero. -/
theorem finset_affine_separation (S : Finset I) (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ K, ∀ i ∈ S, 0 ≤ f i x) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, (∑ i ∈ S, w i * f i x) ≤ -ε := by
  classical
  have hn' : ¬ ∃ x ∈ K, ∀ i : S, 0 ≤ f i x := by
    rintro ⟨x, hx, h⟩
    exact hn ⟨x, hx, fun i hi => h ⟨i, hi⟩⟩
  obtain ⟨w, hw, ε, hε, h⟩ := finite_affine_separation (f := fun i : S => f i)
    hc hv (fun i => hf i) (fun i => ha i) hn'
  let W (i : I) := if hi : i ∈ S then w ⟨i, hi⟩ else 0
  refine ⟨W, ?_, ε, hε, ?_⟩
  · intro i
    unfold W
    split
    · exact hw _
    · exact le_rfl
  · intro x hx
    rw [← Finset.sum_coe_sort S (fun i => W i * f i x)]
    simpa only [W, dite_eq_left (Subtype.property _)] using h x hx

/-- An infeasible family of continuous affine inequalities admits a uniform
    negative margin with finitely many nonnegative multipliers. -/
theorem compact_affine_separation (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ K, ∀ i, 0 ≤ f i x) :
    ∃ (S : Finset I) (w : I → ℝ), (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, (∑ i ∈ S, w i * f i x) ≤ -ε := by
  obtain ⟨S, hS⟩ := compact_finite_failure hc hf hn
  exact ⟨S, finset_affine_separation S hc hv hf ha hS⟩

end QuantumCommon

