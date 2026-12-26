import EdgeLimits
noncomputable section
namespace SpectralPairs
open Filter Topology
variable {a b c : ℂ} {t : ℝ}

theorem adjacent_mass (p : Admissible a b c) (ht : 0 < t) (lt : t < 1)
    (e : ZeroLine a b c t t t) : a+c-b-1 = 0 := by
  have nb : b ≠ 1 := by
    intro h
    subst b
    rcases equal_edge ht lt e with g|g
    · apply p.ab _ rfl
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show a*(a-1) = 0 by linear_combination g)).resolve_left
      exact pos_nz p.ha
    · apply p.bc rfl
      unfold lastForm at g
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show a*(c-1) = 0 by linear_combination -g)).resolve_left
      exact pos_nz p.ha
  have h := eq_values ht lt e (-1)
  unfold lineGap discr at h
  have q : (firstForm a b c (-1) (-1) * ((-1)*nextForm a b c (-1) (-1)) -
      (-1)^2*(-1)*lastForm a b c)^2 = 0 := by linear_combination -h
  have z := sq_eq_zero_iff.mp q
  unfold firstForm nextForm lastForm at z
  have u : (b-1)*(a+c-b-1) = 0 := by linear_combination -z/2
  exact (mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr nb)

theorem no_equal (p : Admissible a b c) (ht : 0 < t) (lt : t < 1)
    (e : ZeroLine a b c t t t) : False := by
  have m := adjacent_mass p ht lt e
  have nz := pos_nz p.hb
  have n := eq_values ht lt e 2
  rcases equal_edge ht lt e with h|h <;> rcases equal_edge ht lt (e.reverse ht ht ht) with q|q
  · have d : (a-c)*b = 0 := by linear_combination h-q-(a-c)*m
    have ac := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right nz)
    subst c
    have v := (mul_eq_zero.mp (show (a-1)*(a-2) = 0 by linear_combination h-m)).resolve_left
      (sub_ne_zero.mpr (show a ≠ 1 from fun k => p.ac k k))
    have w : b = 3 := by linear_combination 2*v-m
    rw [sub_eq_zero.mp v,w] at n
    norm_num [lineGap,discr,firstForm,nextForm,lastForm] at n
  · exact first_contra p h q
  · exact first_contra p.reverse q h
  · unfold lastForm at h q
    have d : (a-c)*b = 0 := by linear_combination h-q
    have ac := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right nz)
    subst c
    have f : (a-1)*(5*a-4) = 0 := by linear_combination h+(3*a+b-3)*m
    have v := (mul_eq_zero.mp f).resolve_left
      (sub_ne_zero.mpr (show a ≠ 1 from fun k => p.ac k k))
    have u : a = 4/5 := by linear_combination v/5
    have w : b = 3/5 := by linear_combination 2*u-m
    rw [u,w] at n
    norm_num [lineGap,discr,firstForm,nextForm,lastForm] at n

theorem no_adjacent {r : ℝ} (p : Admissible a b c) (ht : 0 < t) (lt : t < 1)
    (hr : 0 < r) (lr : r < 1) (e : ZeroLine a b c t r t) : False := by
  by_cases q : t = r
  · subst r; exact no_equal p ht lt e
  · exact no_first ht lt hr lr q p e

end SpectralPairs
