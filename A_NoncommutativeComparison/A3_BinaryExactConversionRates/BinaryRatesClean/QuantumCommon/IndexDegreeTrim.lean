import QuantumCommon.IndexDegreeSimplex

/-! Coordinate bounds for the total-degree sampling rule. -/
noncomputable section
namespace QuantumCommon
open scoped Classical
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

private theorem indexDegree_collect (w a : ι → ℝ) (S : Finset ℝ) (ha : ∀ i, a i ∈ S)
    (s : ℝ) :
    (∑ i, w i * Real.exp (a i * s)) =
      ∑ x ∈ S, (∑ i with a i = x, w i) * Real.exp (x * s) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := S) (fun i _ => ha i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

private theorem indexDegree_restore (w a : ι → ℝ) (v b : κ → ℝ) (S : Finset ℝ)
    (ha : ∀ i, a i ∈ S) (hb : ∀ j, b j ∈ S)
    (h : ∀ n : ℕ, n < S.card →
      (∑ i, w i * Real.exp (a i * (n : ℝ))) = ∑ j, v j * Real.exp (b j * (n : ℝ)))
    (s : ℝ) : (∑ i, w i * Real.exp (a i * s)) = ∑ j, v j * Real.exp (b j * s) := by
  rw [indexDegree_collect w a S ha, indexDegree_collect v b S hb]
  exact Finset.sum_congr rfl fun x _ => by rw [indexSum_weight_eq_of_samples w a v b S ha hb h x]

private def indexDegree_section (w : ι → ℝ) (X : τ → ι → ℝ) (u : τ)
    (N : ℕ) (k : τ → ℕ) (i : ι) : ℝ :=
  w i * Real.exp (∑ t ∈ Finset.univ.erase u, indexDegree_sample N k t * Real.log (X t i / w i))

private def indexDegree_rate (w : ι → ℝ) (X : τ → ι → ℝ) (u : τ) (N : ℕ) (i : ι) : ℝ :=
  Real.log (X u i / w i) / ((N : ℝ) + 1)

private theorem indexDegree_slice (w : ι → ℝ) (X : τ → ι → ℝ) (u : τ)
    (N : ℕ) (k : τ → ℕ) (n : ℕ) :
    indexDiagReading w X (indexDegree_sample N (Function.update k u n)) =
      ∑ i, indexDegree_section w X u N k i * Real.exp (indexDegree_rate w X u N i * n) := by
  unfold indexDiagReading
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), Real.exp_add, ← mul_assoc]
  have he : (∑ t ∈ Finset.univ.erase u,
      indexDegree_sample N (Function.update k u n) t * Real.log (X t i / w i)) =
      ∑ t ∈ Finset.univ.erase u, indexDegree_sample N k t * Real.log (X t i / w i) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [indexDegree_sample, Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [he]
  unfold indexDegree_section indexDegree_rate indexDegree_sample
  rw [Function.update_self, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_comm (n : ℝ) (Real.log (X u i / w i))]

/-- Distinct likelihood ratios of one row relative to the anchor. -/
def indexDegree_ratios (w : ι → ℝ) (X : τ → ι → ℝ) (u : τ) : Finset ℝ :=
  Finset.univ.image (fun i => X u i / w i)

/-- Only exponents below the number of distinct coordinate values are needed.
The total-degree restriction is retained while restoring the other samples. -/
theorem indexDegree_trim (w : ι → ℝ) (X : τ → ι → ℝ) (v : κ → ℝ) (Y : τ → κ → ℝ)
    (N : ℕ) (d : τ → ℕ)
    (hd : ∀ u, (indexDegree_ratios w X u ∪ indexDegree_ratios v Y u).card ≤ d u)
    (h : ∀ k : τ → ℕ, (∑ t, k t) < N → (∀ t, k t < d t) →
      indexDiagReading w X (indexDegree_sample N k) = indexDiagReading v Y (indexDegree_sample N k))
    (k : τ → ℕ) (hk : (∑ t, k t) < N) :
    indexDiagReading w X (indexDegree_sample N k) = indexDiagReading v Y (indexDegree_sample N k) := by
  suffices he : ∀ S : Finset τ, ∀ q : τ → ℕ, (∑ t, q t) < N → (∀ t, t ∉ S → q t < d t) →
      indexDiagReading w X (indexDegree_sample N q) = indexDiagReading v Y (indexDegree_sample N q)
    from he Finset.univ k hk (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun q hq hs => h q hq (fun t => hs t (by simp))
  | @insert u S hu ih =>
    intro q hq hs
    by_cases hq' : q u < d u
    · apply ih q hq
      intro t ht
      by_cases e : t = u
      · exact e.symm ▸ hq'
      · exact hs t (by simp [ht,e])
    let B := indexDegree_ratios w X u ∪ indexDegree_ratios v Y u
    let A := B.image (fun x => Real.log x / ((N : ℝ) + 1))
    have hA : A.card ≤ d u := Finset.card_image_le.trans (hd u)
    have ha (i : ι) : indexDegree_rate w X u N i ∈ A :=
      Finset.mem_image_of_mem _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun i => X u i / w i) (Finset.mem_univ i)))
    have hb (j : κ) : indexDegree_rate v Y u N j ∈ A :=
      Finset.mem_image_of_mem _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun j => Y u j / v j) (Finset.mem_univ j)))
    have hr (n : ℕ) (hn : n < A.card) :
        indexDiagReading w X (indexDegree_sample N (Function.update q u n)) =
        indexDiagReading v Y (indexDegree_sample N (Function.update q u n)) := by
      have hn' := hn.trans_le hA
      apply ih
      · refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hq
        intro t _
        by_cases e : t = u
        · rw [e, Function.update_self]
          exact hn'.le.trans (le_of_not_gt hq')
        · rw [Function.update_of_ne e]
      · intro t ht
        by_cases e : t = u
        · rwa [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact hs t (by simp [ht,e])
    simp only [indexDegree_slice] at hr
    have hf := indexDegree_restore (indexDegree_section w X u N q) (indexDegree_rate w X u N)
      (indexDegree_section v Y u N q) (indexDegree_rate v Y u N) A ha hb hr (q u)
    rwa [← indexDegree_slice, ← indexDegree_slice, Function.update_eq_self] at hf

end QuantumCommon
