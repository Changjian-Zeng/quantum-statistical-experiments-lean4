import QuantumCommon.GapSum

/-! Disjoint grouping by integer parts and the associated translated centers. -/
noncomputable section
namespace QuantumCommon

variable {B : Type} (e : ℝ) (l : B → ℝ)

/-- Half-open intervals assign each label to exactly one site. -/
def gapBin (b : B) : ℤ := ⌊e * l b⌋

theorem gap_bin_bounds (he : 0 < e) (b : B) :
    (gapBin e l b : ℝ) / e ≤ l b ∧ l b < (gapBin e l b : ℝ) / e + 1 / e := by
  rw [← add_div, div_le_iff₀ he, lt_div_iff₀ he, mul_comm (l b)]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem gap_bin_interval (he : 0 < e) (r : ℤ) (b : B) (hb : gapBin e l b = r) :
    (r : ℝ) / e ≤ l b ∧ l b ≤ (r : ℝ) / e + 1 / e := by
  subst r
  exact ⟨(gap_bin_bounds e l he b).1, (gap_bin_bounds e l he b).2.le⟩

variable [Fintype B]

def gapBins : Finset ℤ := Finset.univ.image (gapBin e l)

theorem gap_bin_mem (b : B) : gapBin e l b ∈ gapBins e l :=
  Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem gap_bins_card : (gapBins e l).card ≤ Fintype.card B :=
  Finset.card_image_le.trans (Finset.card_univ.le)

/-- Summing first over the labels of each occupied site counts every term
once, also when several labels have the same value. -/
theorem gap_bin_sum {M : Type} [AddCommMonoid M] (f : B → M) :
    (∑ r ∈ gapBins e l, ∑ b ∈ Finset.univ.filter (fun b => gapBin e l b = r), f b) =
      ∑ b, f b :=
  Finset.sum_fiberwise_of_maps_to (g := gapBin e l) (fun b _ => gap_bin_mem e l b) f

def gapCenters (η : ℝ) : Finset ℝ :=
  (gapBins e l).image (fun r : ℤ => (r : ℝ) / e - η)

theorem gap_centers_card (η : ℝ) : (gapCenters e l η).card ≤ Fintype.card B :=
  Finset.card_image_le.trans (gap_bins_card e l)

theorem gap_center_mem (η : ℝ) (r : ℤ) (hr : r ∈ gapBins e l) :
    (r : ℝ) / e - η ∈ gapCenters e l η :=
  Finset.mem_image_of_mem _ hr

omit [Fintype B] in
theorem gap_center_distance (η x : ℝ) (r : ℤ) :
    |x - ((r : ℝ) / e - η)| = |x + η - (r : ℝ) / e| := by
  congr 1
  ring

/-- The bound is independent of both the offset and the number of labels. -/
theorem gap_centers_tail (η x H : ℝ) (he : 0 < e)
    (h : ∀ y ∈ gapCenters e l η, H ≤ |x - y|) :
    ∑ r ∈ gapBins e l, Real.exp (-(e * |x + η - (r : ℝ) / e|)) ≤
      4 * Real.exp (-(e * H)) := by
  apply gap_sum_scaled _ _ _ _ he
  intro r hr
  rw [← gap_center_distance e η x r]
  exact h _ (gap_center_mem e l η r hr)

end QuantumCommon
