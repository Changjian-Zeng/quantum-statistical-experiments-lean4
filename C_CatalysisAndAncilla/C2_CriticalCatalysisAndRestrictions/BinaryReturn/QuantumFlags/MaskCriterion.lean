import QuantumFlags.AtomCounts
import QuantumFlags.OrderedCounts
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


private theorem rank_cut (f : ℕ → ℕ) (N l : ℕ)
    (mono : Monotone f) (top : ∀ k, l ≤ k → f k = N) :
    (∀ k, ((Finset.range N).filter fun u => countQuantile f u ≤ k).card = f k) ∧
    ∀ u, u < N → ∀ k, countQuantile f u ≤ k ↔ u < f k := by
  have iffcut (u) (hu : u < N) (k) : countQuantile f u ≤ k ↔ u < f k := by
    classical
    have h : ∃ n, u < f n := ⟨l, by rw [top l le_rfl]; exact hu⟩
    rw [countQuantile, dite_eq_left h]
    exact ⟨fun hle => lt_of_lt_of_le (Nat.find_spec h) (mono hle),
      fun hk => Nat.find_min' h hk⟩
  refine ⟨fun k => ?_, iffcut⟩
  have hb : f k ≤ N := (mono (le_max_left k l)).trans (top _ (le_max_right k l)).le
  have he : (Finset.range N).filter (fun u => countQuantile f u ≤ k) =
      Finset.range (f k) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun ⟨hu,h⟩ => (iffcut u hu k).mp h, fun h =>
      ⟨h.trans_le hb, (iffcut u (h.trans_le hb) k).mpr h⟩⟩
  rw [he, Finset.card_range]

private theorem full_mass (n a b d k : ℕ) (h : n + d ≤ k) :
    binomialMass n a b d k = (a+b)^n := by
  unfold binomialMass
  rw [add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_left (show j + d ≤ k by have := Finset.mem_range.mp hj; omega)]
  simp only [Nat.cast_id]
  ring

/-- An integer comparison of shifted binomial tails suffices. -/
theorem masks_of_cuts (n m d c : ℕ) (eq : 15^m = c * 15^n)
    (cuts : ∀ k, c * binomialMass n 4 11 d k ≤ binomialMass m 11 4 0 k) :
    ∃ g : Finset (Fin n) → Finset (Fin m) → ℝ,
    (∀ s t, 0 ≤ g s t) ∧
    (∀ s t, d + s.card < t.card → g s t = 0) ∧
    (∀ s, ∑ t, g s t = (4/15 : ℝ)^s.card * (11/15 : ℝ)^(n-s.card)) ∧
    (∀ t, ∑ s, g s t = (11/15 : ℝ)^t.card * (4/15 : ℝ)^(m-t.card)) := by
  let N := 15^m
  let leftQ := countQuantile (fun k => c * binomialMass n 4 11 d k)
  let rightQ := countQuantile (binomialMass m 11 4 0)
  obtain ⟨src,ls⟩ := rank_cut (fun k => c * binomialMass n 4 11 d k) N (n+d)
    (fun _ _ h => Nat.mul_le_mul_left c (binomialMass_mono _ _ _ _ h))
    (fun k hk => by rw [full_mass n 4 11 d k hk]; exact eq.symm)
  obtain ⟨raw,rs⟩ := rank_cut (binomialMass m 11 4 0) N (m+0)
    (binomialMass_mono _ _ _ _) (fun k hk => by rw [full_mass m 11 4 0 k hk])
  have tgt : ∀ k, ((Finset.range N).filter fun u => rightQ u ≤ k).card =
      1 * binomialMass m 11 4 0 k := by intro k; rw [one_mul]; exact raw k
  have ordQ {u : ℕ} (hu : u < N) : rightQ u ≤ leftQ u :=
    (rs u hu _).mpr (lt_of_lt_of_le ((ls u hu _).mp le_rfl) (cuts _))
  have den : (N : ℝ) = c * (15:ℝ)^n := by unfold N; exact_mod_cast eq
  have denR : (N : ℝ) = ↑(1:ℕ) * (15:ℝ)^m := by simp [N]
  have hc : (c : ℝ) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at den
    exact (by unfold N; positivity : (0:ℝ) < N).ne' den
  let g := fun (s : Finset (Fin n)) (t : Finset (Fin m)) =>
    (∑ u ∈ Finset.range N, drawMask d (leftQ u) s *
      drawMask 0 (rightQ u) t) / (N : ℝ)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (draw_nonneg _ _ _) (draw_nonneg _ _ _)) (Nat.cast_nonneg _)
  · intro s t h
    unfold g
    rw [Finset.sum_eq_zero (by
      intro u hu
      have ord := ordQ (Finset.mem_range.mp hu)
      unfold drawMask
      split_ifs <;> first | omega | simp), zero_div]
  · intro s
    unfold g
    rw [← Finset.sum_div, Finset.sum_comm]
    refine Eq.trans ?_ (draw_marginal n 4 11 d c N _ src hc den s)
    refine congrArg (fun v : ℝ => v / (N : ℝ)) ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum, draw_mass m 11 4 0 1 N _ tgt u hu, mul_one]
  · intro t
    unfold g
    rw [← Finset.sum_div, Finset.sum_comm]
    refine Eq.trans ?_ (draw_marginal m 11 4 0 1 N _ tgt (by norm_num) denR t)
    refine congrArg (fun v : ℝ => v / (N : ℝ)) ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_mul, draw_mass n 4 11 d c N _ src u hu, one_mul]

end QuantumFlags
