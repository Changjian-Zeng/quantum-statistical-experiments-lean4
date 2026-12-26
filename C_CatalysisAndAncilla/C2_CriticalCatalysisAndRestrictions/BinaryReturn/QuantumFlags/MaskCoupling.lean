import QuantumFlags.AtomCounts
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! Lift a common ordered count sample to two random subsets by drawing uniformly
among the subsets of the prescribed size on each side. -/
noncomputable section
namespace QuantumFlags

private def drawMask {n : ℕ} (d m : ℕ) (s : Finset (Fin n)) : ℝ :=
  if m = s.card + d then (n.choose s.card : ℝ)⁻¹ else 0

private theorem mask_card {n : ℕ} (s : Finset (Fin n)) : s.card ≤ n := by
  simpa using Finset.card_le_univ s

private theorem choose_nonzero {j n : ℕ} (hj : j ≤ n) : (n.choose j : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos hj).ne'

private theorem draw_total (d j n : ℕ) (hj : j ≤ n) :
    ∑ s : Finset (Fin n), drawMask d (j + d) s = 1 := by
  let A := (Finset.univ : Finset (Fin n)).powersetCard j
  have ew (s : Finset (Fin n)) :
      drawMask d (j+d) s = if s ∈ A then (n.choose j : ℝ)⁻¹ else 0 := by
    by_cases h : s.card = j
    · simp [A, drawMask, Finset.mem_powersetCard, h]
    · simp [A, drawMask, Finset.mem_powersetCard, h, Ne.symm h]
  have hf : Finset.univ.filter (fun s => s ∈ A) = A := by ext; simp
  simp_rw [ew]
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
  simp only [A, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact mul_inv_cancel₀ (choose_nonzero hj)

private theorem draw_marginal (n a b d c N : ℕ) (q : ℕ → ℕ)
    (cuts : ∀ k, ((Finset.range N).filter fun u => q u ≤ k).card =
      c * binomialMass n a b d k)
    (hc : (c : ℝ) ≠ 0) (den : (N : ℝ) = c * (15:ℝ)^n) (s : Finset (Fin n)) :
    (∑ u ∈ Finset.range N, drawMask d (q u) s) / (N : ℝ) =
      (a/15 : ℝ)^s.card * (b/15 : ℝ)^(n-s.card) := by
  have hs := mask_card s
  unfold drawMask
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    binomial_atom_card n a b d c N q cuts _ hs, den]
  push_cast
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hs]
  have cancel (x y : ℝ) :
      c * (n.choose s.card * x * y) * (n.choose s.card : ℝ)⁻¹ = c * (x * y) := by
    calc
      _ = c * (x * y) * (n.choose s.card * (n.choose s.card : ℝ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (choose_nonzero hs), mul_one]
  rw [cancel, mul_div_mul_left _ _ hc]

private theorem draw_mass (n a b d c N : ℕ) (q : ℕ → ℕ)
    (cuts : ∀ k, ((Finset.range N).filter fun u => q u ≤ k).card =
      c * binomialMass n a b d k) (u : ℕ) (hu : u ∈ Finset.range N) :
    ∑ s : Finset (Fin n), drawMask d (q u) s = 1 := by
  obtain ⟨j,hj,h⟩ := binomial_atom_index n a b d c N q cuts u hu
  rw [h]
  exact draw_total _ _ _ hj

private theorem draw_nonneg {n : ℕ} (d m : ℕ) (s : Finset (Fin n)) :
    0 ≤ drawMask d m s := by
  unfold drawMask
  split <;> positivity

theorem mask_coupling : ∃ g : Finset (Fin 28) → Finset (Fin 29) → ℝ,
    (∀ s t, 0 ≤ g s t) ∧
    (∀ s t, 14 + s.card < t.card → g s t = 0) ∧
    (∀ s, ∑ t, g s t = (4/15 : ℝ)^s.card * (11/15 : ℝ)^(28-s.card)) ∧
    (∀ t, ∑ s, g s t = (11/15 : ℝ)^t.card * (4/15 : ℝ)^(29-t.card)) := by
  let N : ℕ := 15^29
  have src : ∀ k, ((Finset.range N).filter fun u => sourceQuantile u ≤ k).card =
      15 * binomialMass 28 4 11 14 k := source_quantile_card
  have tgt : ∀ k, ((Finset.range N).filter fun u => targetQuantile u ≤ k).card =
      1 * binomialMass 29 11 4 0 k := by
    intro k
    rw [one_mul]
    exact target_quantile_card k
  let g := fun (s : Finset (Fin 28)) (t : Finset (Fin 29)) =>
    (∑ u ∈ Finset.range N, drawMask 14 (sourceQuantile u) s *
      drawMask 0 (targetQuantile u) t) / (N : ℝ)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (draw_nonneg _ _ _) (draw_nonneg _ _ _)) (Nat.cast_nonneg _)
  · intro s t h
    unfold g
    rw [Finset.sum_eq_zero (by
      intro u hu
      have ord := ordered_counts (Finset.mem_range.mp hu)
      unfold drawMask
      split_ifs <;> first | omega | simp), zero_div]
  · intro s
    unfold g
    rw [← Finset.sum_div, Finset.sum_comm]
    refine Eq.trans ?_ (draw_marginal 28 4 11 14 15 N _ src (by norm_num)
      (by norm_num [N]) s)
    refine congrArg (fun v : ℝ => v / (N : ℝ)) ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum, draw_mass 29 11 4 0 1 N _ tgt u hu, mul_one]
  · intro t
    unfold g
    rw [← Finset.sum_div, Finset.sum_comm]
    refine Eq.trans ?_ (draw_marginal 29 11 4 0 1 N _ tgt (by norm_num)
      (by norm_num [N]) t)
    refine congrArg (fun v : ℝ => v / (N : ℝ)) ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_mul, draw_mass 28 4 11 14 15 N _ src u hu, one_mul]

end QuantumFlags
