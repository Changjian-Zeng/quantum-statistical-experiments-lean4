import BlockGap
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

structure ArrowData (Z : Mat 3) (a b v : ℂ) : Prop where
  tr : Z 0 0 + Z 1 1 = v*(a+1)
  last : Z 2 2 = v*b
  first : corner Z 0 1 = v^2*a
  mixed : corner Z 1 2 + corner Z 2 0 = v^2*(a+2*b-1)
  total : Z.det = v^3*(a+b-1)
  nz : v ≠ 0
  na : a ≠ 0
  ns : a+b ≠ 0
  nd : a+b-1 ≠ 0
  ua : a ≠ 1
  ub : b ≠ 1

theorem discr_scale (x y t s d f v : ℂ) :
    discr (f^2*x) (f^2*y) (f*v*t) ((f*v)^2*s) ((f*v)^3*d) =
    (f^6*(f*v)^6)*discr x y t s d := by unfold discr; ring

variable {Z X : Mat 3} {w : Fin 3 → ℝ} {a b v : ℂ}

theorem block_gap (p : ArrowData Z a b v) (e : w 0 = w 1)
    (i k : Fin 3) (j : ℕ) (x y f z : ℂ) (hf : f = (w 0 : ℂ)^j)
    (hx : ((w i : ℂ)^j + (w k : ℂ)^j)^2 = f^2*x) (hy : (w i : ℂ)^j*(w k : ℂ)^j = f^2*y)
    (hz : (w 2 : ℂ)^j = f*z) :
    gap Z w i k j = (f^6*(f*v)^6)*discr x y (a+1+b*z) (a+(a+2*b-1)*z) ((a+b-1)*z) := by
  unfold gap
  dsimp only
  rw [hx,hy, ← discr_scale,trace_fin_three, twist_second]
  congr 1
  · simp only [twist, diagonal_mul, ← e, ← hf, hz, p.last]
    linear_combination f * p.tr
  · simp only [mul_pow, ← e, ← hf, hz, p.first]
    linear_combination f^2*z * p.mixed
  · simp only [twist,det_mul,det_diagonal, Fin.prod_univ_three, ← e, ← hf,hz,p.total]
    ring

theorem ratio_discr (a b z : ℂ) :
    discr ((1+z)^2) z (a+1+b*z) (a+(a+2*b-1)*z) ((a+b-1)*z) =
      z^2*ratio (a+1) b a (a+2*b-1) (a+b-1) z := by
  unfold ratio
  generalize a+1+b*z = t
  generalize a+(a+2*b-1)*z = s
  generalize a+b-1 = d
  unfold discr reduced
  ring

theorem dual_separation (p : ArrowData Z a b v) (hw : ∀ i, 0 < w i)
    (e : w 0 = w 1) (ne : w 2 ≠ w 0) :
    (∃ j, gap Z w 0 1 j ≠ 0) ∧ (∃ j, gap Z w 1 2 j ≠ 0) ∧ (∃ j, gap Z w 2 0 j ≠ 0) := by
  let r := w 2 / w 0
  let f (j : ℕ) := (w 0 : ℂ)^j
  let z (j : ℕ) := (r : ℂ)^j
  have hr : 0 < r := div_pos (hw 2) (hw 0)
  have nr : r ≠ 1 := fun t => ne ((div_eq_one_iff_eq (hw 0).ne').mp t)
  have nz (j) : z j ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hr.ne')
  have nf (j) : f j ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr (hw 0).ne')
  have m (j) : f j^6*(f j*v)^6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (nf j)) (pow_ne_zero _ (mul_ne_zero (nf j) p.nz))
  have hz (j) : (w 2 : ℂ)^j = f j*z j := by
    simp only [f,z,r,Complex.ofReal_div,div_pow]
    rw [mul_div_cancel₀ _ (nf j)]
  have same : ∃ j, gap Z w 0 1 j ≠ 0 := by
    by_contra! h
    have q (j : ℕ) := block_gap p e 0 1 j 4 1 (f j) (z j) rfl
      (by rw [← e]; unfold f; ring) (by rw [← e]; unfold f; ring) (hz j)
    have z0 := same_end hr nr (a+1) b a (a+2*b-1) (a+b-1)
      (fun j => (mul_eq_zero.mp ((q j).symm.trans (h j))).resolve_left (m j))
    have u := (mul_eq_zero.mp z0).resolve_left (pow_ne_zero _ p.na)
    exact p.ua (sub_eq_zero.mp (sq_eq_zero_iff.mp (show (a-1)^2=0 by linear_combination u)))
  have diff : ∃ j, gap Z w 1 2 j ≠ 0 := by
    by_contra! h
    have q (j : ℕ) := block_gap p e 1 2 j ((1+z j)^2) (z j) (f j) (z j) rfl
      (by rw [← e, hz]; change (f j+_)^2 = _; ring)
      (by rw [← e, hz]; change f j*_ = _; ring) (hz j)
    have u (j) : ratio (a+1) b a (a+2*b-1) (a+b-1) (z j) = 0 := by
      have t := (mul_eq_zero.mp ((q j).symm.trans (h j))).resolve_left (m j)
      rw [ratio_discr] at t
      exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ (nz j))
    exact ratio_impossible p.ns p.ua p.ub p.nd (low_end hr nr _ _ _ _ _ u) (high_end hr nr _ _ _ _ _ u)
  refine ⟨same,diff,?_⟩
  obtain ⟨j,hj⟩ := diff
  use j
  unfold gap at *
  dsimp only at hj ⊢
  rwa [add_comm (↑(w 2)^j : ℂ), mul_comm (↑(w 2)^j : ℂ), e]

end SpectralPairs
