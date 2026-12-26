import Compression
import SeriesSeparation
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {n m d k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
  {b : Fin n → ℝ} {c : Fin k → ℝ}

def halfPower (b : Fin n → ℝ) (s : ℝ) := diagReal (fun i => b i ^ ((s-1)/2))

theorem scaled_pos (p : Support A B X b) (s : ℝ) : (turn (halfPower b s) X).PosDef := by
  apply p.faithful.mul_mul_conjTranspose_same
  intro v w e
  funext i
  have t := congrFun e i
  simp only [halfPower, diagReal, vecMul_diagonal] at t
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (p.positive i) _).ne') t

def rootsAt (p : Support A B X b) (s : ℝ) := (scaled_pos p s).isHermitian.eigenvalues

def atoms (p : Support A B X b) (j : ℕ) (i : Fin n) := rootsAt p j i / b i ^ j

def curve (p : Support A B X b) (u : ℝ) :=
  ∑ i, rootsAt p u⁻¹ i ^ u

theorem atoms_pos (p : Support A B X b) (j : ℕ) (i : Fin n) : 0 < atoms p j i :=
  div_pos ((scaled_pos p j).eigenvalues_pos i) (pow_pos (p.positive i) _)

theorem curve_at (p : Support A B X b) {j : ℕ} (hj : 0 < j) :
    curve p (j : ℝ)⁻¹ = moment b (atoms p j) (j : ℝ)⁻¹ := by
  unfold curve moment
  rw [inv_inv]
  apply Finset.sum_congr rfl
  intro i _
  have hb := p.positive i
  have hx : 0 < rootsAt p j i := (scaled_pos p j).eigenvalues_pos _
  rw [mul_comm _ (Real.log _), ← Real.rpow_def_of_pos (atoms_pos p j i), atoms,
    Real.div_rpow hx.le (pow_pos hb j).le, ← Real.rpow_natCast_mul hb.le,
    mul_inv_cancel₀ (by exact_mod_cast hj.ne'), Real.rpow_one, mul_div_cancel₀ _ hb.ne']

theorem half_square (p : Support A B X b) (j : ℕ) :
    (halfPower b (↑(j+1 : ℕ)))ᴴ * halfPower b (↑(j+1 : ℕ)) =
      diagonal (fun i => (b i : ℂ) ^ j) := by
  rw [halfPower, diagReal, diagonal_conjTranspose, diagonal_mul_diagonal]
  apply diagonal_eq_diagonal_iff.mpr
  intro i
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.rpow_add (p.positive i), Nat.cast_add, Nat.cast_one]
  rw [show ((j : ℝ) + 1 - 1) / 2 + (↑j + 1 - 1) / 2 = j by ring,
    Real.rpow_natCast, Complex.ofReal_pow]

theorem atoms_factor (p : Support A B X b) (j : ℕ) : atomData X b j (atoms p (j+1)) := by
  have e := (scaled_pos p (↑(j+1 : ℕ))).isHermitian.charpoly_eq
  unfold atomData twist
  rw [← half_square p, Matrix.mul_assoc, charpoly_mul_comm, ← turn, e]
  apply Finset.prod_congr rfl
  intro i _
  rw [atoms, mul_div_cancel₀ _ (pow_pos (p.positive i) _).ne']
  rfl

def difference (p : Support A B X b) (q : Support C D Y c) (j : ℕ) (u : ℝ) :=
  moment b (atoms p j) u - moment c (atoms q j) u

theorem recover_atoms (p : Support A B X b) (q : Support C D Y c)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q)) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : Set.EqOn (curve p) (curve q) (Set.Ioo l r)) :
    ∀ᶠ j in atTop, mass b (atoms p j) = mass c (atoms q j) := by
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hr
  have a := hp.eqOn_of_preconnected_of_eventuallyEq hq isPreconnected_Ioi
    (show u ∈ Set.Ioi 0 from hl.trans_lt hu.1) (h.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu))
  have z : ∀ᶠ j : ℕ in atTop, difference p q j (j : ℝ)⁻¹ = 0 := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [difference, ← curve_at p hj, ← curve_at q hj, sub_eq_zero]
    exact a (show 0 < (j : ℝ)⁻¹ by positivity)
  filter_upwards [separate E z] with j hj
  apply mass_of_interval (atoms_pos p j) (atoms_pos q j) (show (-1 : ℝ) < 1 by norm_num)
  exact fun t ht => sub_eq_zero.mp (hj t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))

theorem interval_to_both (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : ∀ᶠ j in atTop, Function.Injective (atoms p j))
    (iy : ∀ᶠ j in atTop, Function.Injective (atoms q j))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : Set.EqOn (curve p) (curve q) (Set.Ioo l r)) :
    n = k ∧ Both A B C D := by
  obtain ⟨N,t⟩ := eventually_atTop.mp ((recover_atoms p q hp hq E hl hr h).and (ix.and iy))
  apply supported_atoms p q hn (N := N)
  intro j l _
  obtain ⟨a,f,g⟩ := t (j+1) (by omega)
  exact ⟨_,_,atoms_factor p j,atoms_factor q j,f,g,a⟩

end SpectralPairs
