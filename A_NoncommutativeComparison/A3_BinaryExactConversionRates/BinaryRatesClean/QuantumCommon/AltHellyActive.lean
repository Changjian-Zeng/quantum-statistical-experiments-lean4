import QuantumCommon.AltHellySaddle

noncomputable section
namespace QuantumCommon

variable {E J Z : Type} {n : ℕ} {K : Set E} {f : J → E → ℝ} {r : ℝ}
  {q : Fin n → J} {w : Fin n → ℝ}

/-- Positive weights can occur only on directions that are tight at
    every primal optimizer. -/
theorem saddle_active (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ y ∈ K, (∑ i, w i * f (q i) y) ≤ r)
    {x : E} (hx : x ∈ K) (hl : ∀ j, r ≤ f j x) (i : Fin n) (hi : 0 < w i) :
    f (q i) x = r := by
  have hp (k : Fin n) : 0 ≤ w k * (f (q k) x - r) :=
    mul_nonneg (hw k) (sub_nonneg.mpr (hl _))
  have he : ∑ k, w k * (f (q k) x - r) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun k _ => hp k)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    exact sub_nonpos.mpr (hu x hx)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp he i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')

/-- Only the directions with positive weight are needed to test an arbitrary
    threshold. The maximizing point need not depend on that threshold. -/
theorem saddle_threshold_iff (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ y ∈ K, (∑ i, w i * f (q i) y) ≤ r)
    {x : E} (hx : x ∈ K) (hl : ∀ j, r ≤ f j x) (t : ℝ) :
    (∃ y ∈ K, ∀ i, 0 < w i → t ≤ f (q i) y) ↔ t ≤ r := by
  constructor
  · rintro ⟨y,hy,h⟩
    calc
      t = ∑ i, w i * t := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, w i * f (q i) y := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hw i).eq_or_lt with hi | hi
        · rw [← hi,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (h i hi) hi.le
      _ ≤ r := hu y hy
  · exact fun h => ⟨x,hx,fun i _ => h.trans (hl (q i))⟩

/-- A single nonempty finite set of projected parameters preserves
    feasibility at every threshold. Each selected parameter has a tight
    direction at every primal optimizer. -/
theorem saddle_projection (p : J → Z) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ y ∈ K, (∑ i, w i * f (q i) y) ≤ r)
    {x : E} (hx : x ∈ K) (hl : ∀ j, r ≤ f j x) :
    ∃ T : Finset Z, T.Nonempty ∧ T.card ≤ n ∧
      (∀ z ∈ T, ∃ j, p j = z ∧ ∀ y ∈ K, (∀ k, r ≤ f k y) → f j y = r) ∧
      ∀ t : ℝ, (∃ y ∈ K, ∀ j, p j ∈ T → t ≤ f j y) ↔ t ≤ r := by
  classical
  let S := Finset.univ.filter fun i => 0 < w i
  let T := S.image fun i => p (q i)
  have hm (i : Fin n) (hi : 0 < w i) : p (q i) ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  refine ⟨T,?_,?_,?_,?_⟩
  · by_contra h
    have hz : ∀ i, w i = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hi => h ⟨_,hm i hi⟩) (hw i)
    simp [hz] at hs
  · exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨q i,rfl,fun _ hy h => saddle_active hw hs hu hy h i (Finset.mem_filter.mp hi).2⟩
  · intro t
    constructor
    · rintro ⟨y,hy,h⟩
      exact (saddle_threshold_iff hw hs hu hx hl t).mp ⟨y,hy,fun i hi => h _ (hm i hi)⟩
    · exact fun h => ⟨x,hx,fun j _ => h.trans (hl j)⟩

end QuantumCommon
