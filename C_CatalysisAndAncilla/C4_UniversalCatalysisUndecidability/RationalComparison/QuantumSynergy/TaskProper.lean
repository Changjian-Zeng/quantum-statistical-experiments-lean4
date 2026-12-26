import QuantumSynergy.TaskData
import Mathlib.Data.Matrix.Basis

/-! A proper set of hypotheses omits some label. Send the star and the
omitted input label to that label, and distribute each remaining input
uniformly over the other allowed output labels. -/
noncomputable section
namespace QuantumSynergy
open Matrix CatalystCenterPetz

private theorem fixed_entry {n m : ℕ} (i : Fin n) (f : Fin m → ℂ) :
    (∑ j, Matrix.single i i (f j)) = Matrix.single i i (∑ j, f j) := by
  ext a b
  by_cases h : i = a ∧ i = b <;> simp [Matrix.sum_apply, Matrix.single, h]

/-- Matrix units scaled by the square roots of the transition weights
give one physical channel for all diagonal inputs. -/
private theorem diagonal_channel {n m : ℕ} (W : Fin m → Fin n → ℝ)
    (nn : ∀ y x, 0 ≤ W y x) (mass : ∀ x, ∑ y, W y x = 1) :
    ∃ T : CPTPMap n m, ∀ a : Fin n → ℝ,
      T.apply (diagonal fun x => (a x : ℂ)) =
        diagonal fun y => ((∑ x, W y x * a x : ℝ) : ℂ) := by
  let K (p : Fin (m*n)) : Matrix (Fin m) (Fin n) ℂ :=
    let t : Fin m × Fin n := finProdFinEquiv.symm p
    Matrix.single t.1 t.2 (Real.sqrt (W t.1 t.2) : ℂ)
  have sq (y x) : (Real.sqrt (W y x) : ℂ) * (Real.sqrt (W y x) : ℂ) = (W y x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nn y x)]
  have tp : ∑ p, (K p)ᴴ * K p = 1 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [K, Equiv.symm_apply_apply, Matrix.conjTranspose_single, RCLike.star_def,
      Complex.conj_ofReal, Matrix.single_mul_single_same, sq, fixed_entry,
      ← Complex.ofReal_sum, mass, Complex.ofReal_one, Matrix.sum_single_one]
  refine ⟨⟨m*n,K,tp⟩, fun a => ?_⟩
  change (∑ p, K p * (diagonal fun x => (a x : ℂ)) * (K p)ᴴ) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have step (y x) : (Real.sqrt (W y x) : ℂ) * (a x : ℂ) * (Real.sqrt (W y x) : ℂ) =
      ((W y x * a x : ℝ) : ℂ) := by
    rw [mul_right_comm, sq, Complex.ofReal_mul]
  simp only [K, Equiv.symm_apply_apply, Matrix.conjTranspose_single, RCLike.star_def,
    Complex.conj_ofReal, Matrix.single_mul_mul_single, Matrix.diagonal_apply_eq, step,
    fixed_entry, ← Complex.ofReal_sum, Matrix.sum_single_eq_diagonal]

variable {h : ℕ} (q : ℕ)

private def avoid (k j y : Fin h) : ℝ :=
  if y = k then 0 else if y = j then 0 else 1 / ((h : ℝ) - 2)

private theorem avoid_total (hh : 3 ≤ h) (k j : Fin h) (ne : j ≠ k) :
    ∑ y, avoid k j y = 1 := by
  have den : (2 : ℝ) < h := by exact_mod_cast hh
  have f (y) : avoid k j y =
      (1 - (if y = k then 1 else 0) - (if y = j then 1 else 0)) / ((h : ℝ) - 2) := by
    by_cases a : y = k
    · subst y
      simp [avoid, Ne.symm ne]
    · by_cases b : y = j <;> simp [avoid, a, b, ne]
  simp_rw [f]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp
  exact (div_eq_iff (sub_pos.mpr den).ne').mpr (by ring)

private def transition (k y : Fin h) : Fin (h+1) → ℝ :=
  Fin.cons (if y = k then 1 else 0)
    (fun j => if j = k then (if y = k then 1 else 0) else avoid k j y)

private theorem transition_total (hh : 3 ≤ h) (k : Fin h) (x : Fin (h+1)) :
    ∑ y, transition k y x = 1 := by
  cases x using Fin.cases with
  | zero => simp [transition]
  | succ j =>
    by_cases ne : j = k
    · simp [transition, ne]
    · simp [transition, ne, avoid_total hh k j ne]

private theorem transition_output (hh : 3 ≤ h) (k i y : Fin h) (hi : i ≠ k) :
    ∑ x, transition k y x * inputLaw q i x = outputLaw q i y := by
  rw [Fin.sum_univ_succ]
  by_cases e : y = k
  · subst y
    have f (j : Fin h) : transition k k j.succ * inputLaw q i j.succ =
        if j = k then small q h else 0 := by
      by_cases eq : j = k <;> simp [eq, transition, avoid, inputLaw, Ne.symm hi]
    simp_rw [f]
    simp [transition, inputLaw, outputLaw, Ne.symm hi, common]
  · have f (j : Fin h) : transition k y j.succ * inputLaw q i j.succ =
        avoid k y j * small q h +
          (if j = i then avoid k y i * (peak q h - small q h) else 0) := by
      by_cases a : j = k
      · subst j
        simp [transition, e, avoid, Ne.symm hi]
      by_cases b : j = y
      · subst j
        by_cases c : y = i <;> simp [transition, e, avoid, c, hi]
      by_cases c : j = i
      · subst j
        simp [transition, inputLaw, avoid, a, b, Ne.symm b, e]
        ring
      · simp [transition, inputLaw, avoid, a, b, Ne.symm b, e, c]
    simp_rw [f]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, avoid_total hh k y e]
    by_cases eq : y = i
    · subst y
      simp [transition, outputLaw, avoid, hi]
    · simp [transition, outputLaw, avoid, hi, e, eq, Ne.symm eq]
      have den : (2 : ℝ) < h := by exact_mod_cast hh
      unfold peak
      field_simp [(sub_pos.mpr den).ne']
      ring

/-- Every proper restriction is converted exactly by a single channel. -/
theorem universal_proper (hh : 3 ≤ h) (S : Finset (Fin h)) (hs : S ≠ Finset.univ) :
    ∃ T : CPTPMap (h+1) h, ∀ t : ℕ, ∀ i ∈ S, T.apply (sourceAt t h i) = targetAt t h i := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
    by_contra! all
    exact hs (Finset.eq_univ_of_forall all)
  have nn (y x) : 0 ≤ transition k y x := by
    have den : (2 : ℝ) < h := by exact_mod_cast hh
    cases x using Fin.cases with
    | zero => simp only [transition, Fin.cons_zero]; split <;> norm_num
    | succ j =>
      simp only [transition, Fin.cons_succ, avoid]
      split_ifs <;> first | exact div_nonneg zero_le_one (sub_pos.mpr den).le | norm_num
  obtain ⟨T, action⟩ := diagonal_channel (transition k) nn (transition_total hh k)
  refine ⟨T, fun t i hi => ?_⟩
  have ne : i ≠ k := fun e => hk (e ▸ hi)
  unfold sourceAt targetAt
  rw [action]
  simp_rw [fun y => transition_output t hh k i y ne]

theorem task_proper (hh : 3 ≤ h) (S : Finset (Fin h)) (hs : S ≠ Finset.univ) :
    SubsetExactConvertible S (sourceAt q h) (targetAt q h) := by
  obtain ⟨T, act⟩ := universal_proper hh S hs
  exact ⟨T,act q⟩

end QuantumSynergy
