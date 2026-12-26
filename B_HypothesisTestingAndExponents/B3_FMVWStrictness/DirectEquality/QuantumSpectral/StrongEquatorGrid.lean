import QuantumSpectral.StrongEquatorRate
import QuantumSpectral.StrongEquatorFinite
import QuantumSpectral.ReadoutMix

/-! Sharp cardinality of exact internal samples for the fixed central null state. -/
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {F : Set (Space 2)} {n : ℕ} {r : ℝ}

private theorem mix_pair {f g : Space 2 → ℝ} (hf : Readout 2 n f) (hg : Readout 2 n g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Readout 2 n (fun Z => t * f Z + (1-t) * g Z) := by
  let a : Fin 2 → Space 2 → ℝ := ![f,g]
  let w : Fin 2 → ℝ := ![t,1-t]
  have ha : ∀ i, Readout 2 n (a i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  simpa only [Fin.sum_univ_two, a, w, Matrix.cons_val_zero, Matrix.cons_val_one] using
    readout_mix ha hw (by simp [Fin.sum_univ_two,w])

/-- At low thresholds every nonempty internal sample already attains success one. -/
theorem equator_low_exact (sub : F ⊆ equator) (ne : F.Nonempty) (hr : r ≤ Real.log 2)
    (n : ℕ) : bestSuccess {phaseState 0} F n r = bestSuccess {phaseState 0} equator n r := by
  have hf : StateFamily F := ⟨ne, fun Y hY => equator_family.2 Y (sub hY)⟩
  refine le_antisymm ?_ (best_restrict phase_center_family equator_family phase_center_family
    (Subset.refl _) sub n le_rfl)
  rw [equator_best, max_eq_left (sub_nonpos.mpr hr), mul_zero, Real.exp_zero]
  exact (best_bounds phase_center_family hf n r).2

/-- At a single high threshold, the spare weight in the optimal scaled projection
can be used to accept the center more often while adding zero on every sampled state. -/
theorem equator_grid_gap (sub : F ⊆ equator) (fin : F.Finite) (hne : 0 < n)
    (hn : F.ncard ≤ n) (hr : Real.log 2 < r) :
    bestSuccess {phaseState 0} equator n r < bestSuccess {phaseState 0} F n r := by
  obtain ⟨f,hf,one,b⟩ := equator_test n
  obtain ⟨g,hg,pos,kill⟩ := equator_padded_test sub fin hn
  let t := Real.exp (-(n:ℝ)*(r - Real.log 2))
  have low : 0 < t := Real.exp_pos _
  have high : t < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hne)) (sub_pos.mpr hr))
  rw [equator_best, max_eq_right (sub_nonneg.mpr hr.le)]
  refine (lt_add_of_pos_right t (mul_pos (sub_pos.mpr high) pos)).trans_le ?_
  apply StrongFeasible.le_best _ phase_center_family
  refine ⟨_,mix_pair hf hg ⟨low.le,high.le⟩,?_,?_⟩
  · rintro _ rfl
    rw [one, mul_one]
  · intro Y hY
    rw [b _ (sub hY), kill _ hY, mul_zero, add_zero]
    unfold t
    rw [← Real.exp_add, ← mul_add, sub_add_cancel]

theorem equator_grid_min (sub : F ⊆ equator) (fin : F.Finite) (ne : F.Nonempty)
    (hr : Real.log 2 < r)
    (h : bestSuccess {phaseState 0} F n r = bestSuccess {phaseState 0} equator n r) :
    n+1 ≤ F.ncard := by
  cases n with
  | zero =>
    let _ := fin.fintype
    have _ : Nonempty ↥F := ne.to_subtype
    rw [show F.ncard = Fintype.card ↥F from Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  | succ n =>
    exact Nat.succ_le_of_lt (lt_of_not_ge fun hn =>
      (equator_grid_gap sub fin (Nat.succ_pos n) hn hr).ne h.symm)

/-- A single internal grid works at all thresholds and every length up to N.
Its cardinality is already necessary at length N and any one threshold above log two. -/
theorem equator_exact_grid (N : ℕ) :
    ∃ F : Set (Space 2), F ⊆ equator ∧ F.Finite ∧ F.Nonempty ∧ F.ncard = N+1 ∧
      ∀ n ≤ N, ∀ r : ℝ,
        bestSuccess {phaseState 0} F n r = bestSuccess {phaseState 0} equator n r := by
  obtain ⟨p,w,hw,dom⟩ := phase_blocks N
  let F := range (equatorPoint ∘ p)
  have fin : F.Finite := finite_range _
  have ne : F.Nonempty := range_nonempty _
  have sub : F ⊆ equator := by
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  have hf : StateFamily F := ⟨ne, fun Y hY => equator_family.2 Y (sub hY)⟩
  have eq (n : ℕ) (hn : n ≤ N) (r : ℝ) :
      bestSuccess {phaseState 0} F n r = bestSuccess {phaseState 0} equator n r := by
    rcases le_total r (Real.log 2) with h|h
    · exact equator_low_exact sub ne h n
    refine le_antisymm ?_ (best_restrict phase_center_family equator_family phase_center_family
      (Subset.refl _) sub n le_rfl)
    rw [equator_best, max_eq_right (sub_nonneg.mpr h)]
    exact equator_grid_upper hf hw (dom n hn) (fun i => ⟨i,rfl⟩) r
  refine ⟨F,sub,fin,ne,le_antisymm ?_ (equator_grid_min sub fin ne
    (lt_add_one (Real.log 2)) (eq N le_rfl _)),eq⟩
  let _ := fin.fintype
  let q : Fin (N+1) → ↥F := fun i => ⟨equatorPoint (p i),i,rfl⟩
  have sur : Function.Surjective q := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  rw [show F.ncard = Fintype.card ↥F from Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective q sur

end QuantumSpectral
