import FiveAction

namespace FiveLabelGain
open Matrix
open scoped Kronecker

theorem X_ee (g : G) (p : Bool) : X (.inr (g,p)) e e = 1/2 := by
  norm_num [X, f, e, single_apply]

theorem X_ff (g t : G) (p : Bool) :
    X (.inr (g,p)) (f t) (f t) = if t = g then 1/2 else 0 := by
  norm_num [X, f, e, single_apply, eq_comm]

theorem X_ef (g t : G) (p : Bool) :
    X (.inr (g,p)) e (f t) = if t = g then sign p / 2 else 0 := by
  norm_num [X, f, e, single_apply, eq_comm, div_eq_mul_inv]

theorem X_fe (g t : G) (p : Bool) :
    X (.inr (g,p)) (f t) e = if t = g then sign p / 2 else 0 := by
  norm_num [X, f, e, single_apply, eq_comm, div_eq_mul_inv]

theorem sum_skip (s g : G) :
    ∑ t, skip s t * (K t g : ℂ) = 1 - (K s g : ℂ) := by
  have h (t : G) : skip s t * (K t g : ℂ) =
      (K t g : ℂ) - if s = t then (K t g : ℂ) else 0 := by
    unfold skip
    split <;> simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Complex.ofReal_sum, sum_K]
  simp

theorem main_mass (s g : G) :
    (∑ t, (T s t : ℂ) * (1/2 * (K t g : ℂ))) +
      ((U s g : ℂ) - tau s g / 2) * (1/2 * (K g g : ℂ)) +
      (∑ t, skip s t * ((if s = g then 1/2 else 0) * (K t g : ℂ))) =
        3/4 * (K s g : ℂ) := by
  have h := congrArg Complex.ofReal (mass s g)
  push_cast at h
  have hs (t : G) : (T s t : ℂ) * (1/2 * (K t g : ℂ)) =
      1/2 * ((T s t : ℂ) * (K t g : ℂ)) := by ring
  have hk (t : G) : skip s t * ((if s = g then 1/2 else 0) * (K t g : ℂ)) =
      (if s = g then 1/2 else 0) * (skip s t * (K t g : ℂ)) := by ring
  simp_rw [hs, hk]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_skip]
  by_cases he : s = g
  · subst s
    simp only [ite_true] at h ⊢
    push_cast at h
    linear_combination h / 2
  · simp only [ite_eq_right he] at h ⊢
    push_cast at h
    linear_combination h / 2

theorem scale_C (s g : G) : (tau s g : ℂ) * K g g = K s g := by
  rw [← Complex.ofReal_mul, scale]

theorem at_zero (i : Row) (s : G) :
    ∑ t, ((T s t : ℂ) * (X i e e * label i t) +
      ((U s t : ℂ) - tau s t / 2) * (X i (f t) (f t) * label i t) +
      skip s t * (X i (f s) (f s) * label i t)) =
      Y i 0 0 * label i s := by
  rcases i with _ | ⟨g,p⟩
  · simp [X, f, e, Y, label, ← Finset.sum_mul, ← Complex.ofReal_sum]
  · simp only [X_ee, X_ff, label, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single g (f := fun t => ((U s t : ℂ) - tau s t / 2) *
      ((if t = g then 1/2 else 0) * (K t g : ℂ)))]
    · rw [ite_eq_left rfl, main_mass]
      norm_num [Y]
    · intro t _ ht
      simp [ht]
    · simp

theorem at_cross (i : Row) (s : G) :
    ∑ t, (tau s t : ℂ) * w * (X i e (f t) * label i t) =
      Y i 0 1 * label i s := by
  rcases i with _ | ⟨g,p⟩
  · simp [X, f, e, Y]
  · simp only [X_ef, label, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    norm_num [Y, w, -K_same]
    linear_combination sign p * 23 / 100 * scale_C s g

theorem at_rev (i : Row) (s : G) :
    ∑ t, (tau s t : ℂ) * w * (X i (f t) e * label i t) =
      Y i 1 0 * label i s := by
  have h := at_cross i s
  rcases i with _ | ⟨g,p⟩
  · simp [X, f, e, Y]
  · simpa [X_ef, X_fe, Y] using h

theorem at_one (i : Row) (s : G) :
    ∑ t, (tau s t : ℂ) / 2 * (X i (f t) (f t) * label i t) =
      Y i 1 1 * label i s := by
  rcases i with _ | ⟨g,p⟩
  · simp [X, f, e, Y]
  · simp only [X_ff, label, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    norm_num [Y, -K_same]
    linear_combination scale_C s g / 4

theorem total_action (A : Amplitudes) (i : Row) :
    ∑ s, ∑ t, ∑ j, L A s t j * (X i ⊗ₖ Z i) * (L A s t j)ᴴ = Y i ⊗ₖ Z i := by
  rw [target_tags]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [local_action, kronecker_apply, Z, diagonal_apply_eq, sum_tagged, at_zero,
    at_cross, at_rev, at_one]

end FiveLabelGain
