import SingleCurve

noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {n m d k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b x : Fin n → ℝ} {c y : Fin k → ℝ}

def divergence (p : Support A B X b) (u : ℝ) := Real.log (curve p u) / (u-1)

theorem curve_pos (p : Support A B X b) (u : ℝ) : 0 < curve p u := by
  have hn : Nonempty (Fin n) := by
    by_contra! h
    have t := p.normA
    simp [Matrix.trace] at t
  exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
    ((scaled_pos p _).eigenvalues_pos i) _) Finset.univ_nonempty

theorem moment_interval (p : Support A B X b) (q : Support C D Y c) {l r : ℝ}
    (hl : 0 ≤ l) (hr : l < r)
    (e : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    ∃ a z : ℝ, 0 ≤ a ∧ a < z ∧ Set.EqOn (curve p) (curve q) (Set.Ioo a z) := by
  have f (u) (hu : u ∈ Set.Ioo l r) (h : u ≠ 1) : curve p u = curve q u :=
    Real.log_injOn_pos (curve_pos p u) (curve_pos q u) ((div_left_inj₀ (sub_ne_zero.mpr h)).mp
      (e u hu h))
  by_cases h : l < 1
  · exact ⟨l, min r 1, hl, lt_min hr h, fun u hu =>
      f u ⟨hu.1, (lt_min_iff.mp hu.2).1⟩ (lt_min_iff.mp hu.2).2.ne⟩
  exact ⟨l, r, hl, hr, fun u hu => f u hu (ne_of_gt ((le_of_not_gt h).trans_lt hu.1))⟩

theorem sum_on_diag {Z : Mat n} (h : Z.IsHermitian) (t : Fin n → ℝ) (e : Z = diagReal t)
    (u : ℝ) : ∑ i, h.eigenvalues i ^ u = ∑ i, t i ^ u := by
  have r := h.roots_charpoly_eq_eigenvalues.symm
  have a : Z.charpoly.roots = Multiset.map (fun i => (t i : ℂ)) Finset.univ.val := by
    rw [e, diagReal, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have s := congrArg (fun v : Multiset ℂ => (v.map (fun z => z.re ^ u)).sum) (r.trans a)
  simp only [Multiset.map_map] at s
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact s

theorem diagonal_curve (p : Support A B (diagReal (b*x)) b) (hx : ∀ i, 0 < x i)
    {u : ℝ} (hu : 0 < u) : curve p u = moment b x u := by
  have e : turn (halfPower b u⁻¹) (diagReal (b*x)) =
      diagReal (fun i => (b i ^ u⁻¹) * x i) := by
    rw [turn, halfPower, diagReal, diagReal, diagReal, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    apply diagonal_eq_diagonal_iff.mpr
    intro i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Pi.mul_apply,
      ← Complex.ofReal_mul]
    congr 1
    have eq : b i ^ u⁻¹ = b i ^ ((u⁻¹-1)/2) * b i ^ ((u⁻¹-1)/2) * b i := by
      rw [← Real.rpow_add (p.positive i), show (u⁻¹-1)/2 + (u⁻¹-1)/2 = u⁻¹-1 by ring,
        Real.rpow_sub (p.positive i), Real.rpow_one, div_mul_cancel₀ _ (p.positive i).ne']
    rw [eq]
    ring
  unfold curve rootsAt
  rw [sum_on_diag _ _ e]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.mul_rpow (Real.rpow_pos_of_pos (p.positive i) _).le (hx i).le,
    ← Real.rpow_mul (p.positive i).le, inv_mul_cancel₀ hu.ne', Real.rpow_one,
    Real.rpow_def_of_pos (hx i), mul_comm (Real.log _)]

theorem commuting_pair (p : Support A B (diagReal (b*x)) b)
    (q : Support C D (diagReal (c*y)) c) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) : Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  apply p.both.symm.trans
  refine Both.trans (diagonal_interval p.positive q.positive hx hy hz ?_) q.both
  intro u hu
  have t := ha.trans_lt hu.1
  rw [← diagonal_curve p hx t, ← diagonal_curve q hy t, e hu]

theorem separated_pair (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : ∀ᶠ j in atTop, Function.Injective (atoms p j))
    (iy : ∀ᶠ j in atTop, Function.Injective (atoms q j))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  exact interval_to_both p q hn hp hq E ix iy ha hz e

end SpectralPairs
