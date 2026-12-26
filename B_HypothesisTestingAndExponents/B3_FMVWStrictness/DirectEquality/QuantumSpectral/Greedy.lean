import QuantumSpectral.Step

/-! Sequential tests in nonincreasing order of the weights. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]

private def edge (P : α → Mat ι) (a : α → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else min (a i) (a j) * (P i * P j).trace.re

private def edges (P : α → Mat ι) (a : α → ℝ) (S : Finset α) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, edge P a i j

omit [DecidableEq ι] in
private theorem edges_insert (P : α → Mat ι) (a : α → ℝ) (S : Finset α)
    (k : α) (hk : k ∉ S) (hm : ∀ i ∈ S, a i ≤ a k) :
    edges P a (insert k S) = edges P a S + 2 * ∑ i ∈ S, a i * (P k * P i).trace.re := by
  have ne (i : α) (hi : i ∈ S) : i ≠ k := by
    intro h
    exact hk (h ▸ hi)
  have row : ∑ i ∈ S, edge P a k i = ∑ i ∈ S, a i * (P k * P i).trace.re := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [edge, (ne i hi).symm, min_eq_right (hm i hi)]
  have col : ∑ i ∈ S, edge P a i k = ∑ i ∈ S, a i * (P k * P i).trace.re := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [edge, ne i hi, min_eq_left (hm i hi), Matrix.trace_mul_comm (P i) (P k)]
  have diag : edge P a k k = 0 := by simp [edge]
  unfold edges
  simp only [Finset.sum_insert hk, Finset.sum_add_distrib, row, col, diag]
  ring

/-- A single effect works for every family of input matrices. -/
theorem greedy_uniform (S : Finset α) (P : α → Mat ι) (σ : α → Bool) (a : α → ℝ)
    (hp : ∀ i, Proj (P i)) (ha : ∀ i, 0 ≤ a i) :
    ∃ T : Mat ι, Eff T ∧ ∀ Y : α → Mat ι,
      (∑ i ∈ S, a i * err (σ i) T (Y i)) ≤
      2 * (∑ i ∈ S, a i * sq (Y i - P i)) +
      2 * (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℝ) else
        min (a i) (a j) * (P i * P j).trace.re) := by
  let gap := fun (i : α) (T Z : Mat ι) =>
    a i * err (σ i) T Z - 2 * (a i * sq (Z - P i))
  suffices aux : ∀ R : Finset α, ∃ T : Mat ι, Eff T ∧
      ∀ Z : α → Mat ι, (∑ i ∈ R, gap i T (Z i)) ≤ 2 * edges P a R by
    obtain ⟨T, ht, test⟩ := aux S
    refine ⟨T, ht, fun Y => ?_⟩
    have h := test Y
    simp only [gap, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    exact sub_le_iff_le_add'.mp h
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases empty : R = ∅
    · exact ⟨0, ⟨PosSemidef.zero, by simpa using (PosSemidef.one (n := ι) (R := ℂ))⟩,
        fun _ => by simp [edges, empty]⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image R a (Finset.nonempty_iff_ne_empty.mpr empty)
    let D := R.erase k
    obtain ⟨T, ht, test⟩ := ih D (Finset.erase_ssubset hk)
    let U := step (σ k) (P k) T
    refine ⟨U, step_eff (σ k) (hp k) ht, fun Z => ?_⟩
    let Z' := fun i => (1 - P k) * Z i
    have h := test Z'
    have hit : gap k U (Z k) ≤ 0 := by
      have he := mul_le_mul_of_nonneg_left (step_hit (σ k) (hp k) ht (Z k)) (ha k)
      unfold gap U
      linarith
    have other : (∑ i ∈ D, gap i U (Z i)) ≤
        (∑ i ∈ D, gap i T (Z' i)) + 4 * ∑ i ∈ D, a i * (P k * P i).trace.re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have he := mul_le_mul_of_nonneg_left
        (step_other (σ i) (σ k) (hp k) (hp i) T (Z i)) (ha i)
      unfold gap U Z'
      linarith
    have kn : k ∉ D := Finset.notMem_erase _ _
    have maxD (i) (hi : i ∈ D) := hmax i (Finset.mem_of_mem_erase hi)
    rw [show R = insert k D from (Finset.insert_erase hk).symm, Finset.sum_insert kn,
      edges_insert P a D k kn maxD]
    linarith

theorem greedy (S : Finset α) (P : α → Mat ι) (σ : α → Bool) (a : α → ℝ)
    (Y : α → Mat ι) (hp : ∀ i, Proj (P i)) (ha : ∀ i, 0 ≤ a i) :
    ∃ T : Mat ι, Eff T ∧ (∑ i ∈ S, a i * err (σ i) T (Y i)) ≤
      2 * (∑ i ∈ S, a i * sq (Y i - P i)) +
      2 * (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℝ) else
        min (a i) (a j) * (P i * P j).trace.re) := by
  obtain ⟨T, ht, h⟩ := greedy_uniform S P σ a hp ha
  exact ⟨T, ht, h Y⟩

end QuantumSpectral
