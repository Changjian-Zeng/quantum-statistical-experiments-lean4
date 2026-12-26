import CurveAnalytic
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

def rankIndex (n : ℕ) : Equiv.Perm (Fin n) :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem roots_rank (p : Support A B X b) (s : ℝ) :
    Antitone (rootsAt p s ∘ rankIndex n) := by
  intro i k e
  simp only [Function.comp_apply, rootsAt, IsHermitian.eigenvalues, rankIndex,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (scaled_pos p s).isHermitian.eigenvalues₀_antitone e

theorem normalized_pos (p : Support A B X b) (i : Fin n) :
    0 < (normalized X b i i).re := by
  rw [normalized, diagonal_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (p.positive i)) (Complex.pos_iff.mp p.faithful.diag_pos).1

theorem normalized_trace (p : Support A B X b) (j : ℕ) :
    ∑ i, b i ^ j * (normalized X b i i).re =
    ∑ i, b i ^ j * atoms p j i := by
  have e := congrArg Complex.re (trace_match (spectral_diagonal p j))
  simpa only [trace, diag_apply, twist, diagonal_mul, diagonal_apply_eq, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re] using e

theorem normalized_det (p : Support A B X b) (j : ℕ) :
    (normalized X b).det.re = ∏ i, atoms p j i := by
  have e := det_match (spectral_diagonal p j)
  rw [twist, det_mul, det_diagonal, det_diagonal, Finset.prod_mul_distrib] at e
  have a : ∏ i, (b i : ℂ)^j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (p.positive i).ne')
  rw [mul_left_cancel₀ a e, ← Complex.ofReal_prod, Complex.ofReal_re]

def hi := rankIndex 2 0
def lo := rankIndex 2 1

theorem sum_rank_two (g : Fin 2 → ℝ) : ∑ i, g i = g hi + g lo := by
  rw [← Equiv.sum_comp (rankIndex 2) g, Fin.sum_univ_two]
  rfl

theorem prod_rank_two (g : Fin 2 → ℝ) : ∏ i, g i = g hi * g lo := by
  rw [← Equiv.prod_comp (rankIndex 2) g, Fin.prod_univ_two]
  rfl

variable {X : Mat 2} {b : Fin 2 → ℝ}

def largeRoot (a c d z : ℝ) := (a + z*c + Real.sqrt ((a + z*c)^2 - 4*z*d))/2

theorem largeRoot_eq {a c d x y z : ℝ} (e : a + z*c = x + z*y)
    (f : d = x*y) (h : z*y ≤ x) : largeRoot a c d z = x := by
  rw [largeRoot, e, f, show (x + z*y)^2 - 4*z*(x*y) = (x-z*y)^2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr h)]
  ring

theorem binary_atoms (p : Support A B X b) (j : ℕ) :
    let Z := normalized X b
    let z := (b lo / b hi)^j
    let g := largeRoot (Z hi hi).re (Z lo lo).re Z.det.re z
    atoms p j hi = g ∧ atoms p j lo = Z.det.re / g := by
  have a := normalized_trace p j
  rw [sum_rank_two, sum_rank_two] at a
  have d := normalized_det p j
  rw [prod_rank_two] at d
  have h := pow_pos (p.positive hi) j
  have T : (normalized X b hi hi).re + (b lo / b hi)^j * (normalized X b lo lo).re =
      atoms p j hi + (b lo / b hi)^j * atoms p j lo := by
    apply mul_left_cancel₀ h.ne'
    simp only [div_pow, mul_add, ← mul_assoc, mul_div_cancel₀ _ h.ne']
    exact a
  have O : (b lo / b hi)^j * atoms p j lo ≤ atoms p j hi := by
    apply (mul_le_mul_iff_right₀ h).mp
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ h.ne', atoms, atoms, mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ (pow_pos (p.positive lo) j).ne']
    exact roots_rank p _ (show (0 : Fin 2) ≤ 1 by decide)
  dsimp only
  rw [largeRoot_eq T d O, d, mul_div_cancel_left₀ _ (atoms_pos p j hi).ne']
  exact ⟨rfl,rfl⟩

end SpectralPairs

