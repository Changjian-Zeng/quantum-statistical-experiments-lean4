import PairMaps
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace SpectralPairs
open Matrix

def sq (x : ℂ) := x * star x

theorem sq_star (x : ℂ) : sq (star x) = sq x := by simp [sq, mul_comm]

theorem sq_mul (x y : ℂ) : sq (x*y) = sq x * sq y := by
  simp only [sq, star_mul]
  ring

theorem sq_eq_phase {x y : ℂ} (h : sq x = sq y) :
    ∃ p, Phase p ∧ p*x = y := by
  unfold sq at h
  by_cases a : x = 0
  · subst x
    simp at h
    exact ⟨1, phase_one, by simp [h]⟩
  refine ⟨y / x, ?_, div_mul_cancel₀ _ a⟩
  unfold Phase
  rw [star_div₀, div_mul_div_comm, ← h, div_self (mul_ne_zero a (star_ne_zero.mpr a))]

theorem root_choice {x y : ℂ} (h : sq x = sq y) (k : x + star x = y + star y) :
    x = y ∨ star x = y := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := star x), ← mul_eq_zero]
  unfold sq at h
  linear_combination h - y * k

theorem cycle_phases {x y z a b c : ℂ} (hx : sq x = sq a) (hy : sq y = sq b)
    (hz : sq z = sq c) (he : x*y*z = a*b*c) :
    ∃ p q, Phase p ∧ Phase q ∧ p*x = a ∧ q*y = b ∧ star q * star p * z = c := by
  obtain ⟨p, hp, rfl⟩ := sq_eq_phase hx
  obtain ⟨q, hq, rfl⟩ := sq_eq_phase hy
  obtain ⟨r, hr, rfl⟩ := sq_eq_phase hz
  by_cases h : x = 0
  · refine ⟨star (r*q), q, (hr.mul hq).starred, hq, by simp [h], rfl, ?_⟩
    rw [star_star, mul_comm r, ← mul_assoc, hq.flip, one_mul]
  by_cases k : y = 0
  · refine ⟨p, star (r*p), hp, (hr.mul hp).starred, rfl, by simp [k], ?_⟩
    rw [star_star, mul_assoc r, show p * star p = 1 from hp, mul_one]
  refine ⟨p, q, hp, hq, rfl, rfl, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero h k)
  calc
    _ = (star q * star p) * (x*y*z) := by ring
    _ = _ := by
      rw [he, show star q * star p * (p*x*(q*y)*(r*z)) =
        star p * p * (star q * q) * (x*y*(r*z)) by ring, hp.flip, hq.flip, one_mul, one_mul]

def cycle (X : Mat 3) := X 0 1 * X 1 2 * X 2 0

def corner {n : ℕ} (X : Mat n) (i j : Fin n) := X i i * X j j - X i j * X j i

theorem det_cycle {X : Mat 3} (h : X.IsHermitian) :
    X.det = X 0 0 * X 1 1 * X 2 2 - X 0 0 * sq (X 1 2) - X 1 1 * sq (X 2 0)
      - X 2 2 * sq (X 0 1) + (cycle X + star (cycle X)) := by
  simp only [det_fin_three, cycle, sq, star_mul, h.apply]
  ring

theorem edge_flip {n : ℕ} {X Y : Mat n} (h : X.IsHermitian) (k : Y.IsHermitian)
    (u : Fin n → ℂ) (i j : Fin n) (e : u i * X i j * star (u j) = Y i j) :
    u j * X j i * star (u i) = Y j i := by
  simpa only [star_mul, star_star, h.apply, k.apply, mul_assoc] using congrArg star e

theorem phase_diag {u x y : ℂ} (h : Phase u) (e : x = y) : u*x*star u = y := by
  rw [mul_comm u, mul_assoc, show u * star u = 1 from h, mul_one, e]

theorem same_cycle {X Y : Mat 3} (h : X.IsHermitian) (k : Y.IsHermitian)
    (d : ∀ i, X i i = Y i i) (e : sq (X 0 1) = sq (Y 0 1))
    (f : sq (X 1 2) = sq (Y 1 2)) (g : sq (X 2 0) = sq (Y 2 0))
    (t : cycle X = cycle Y) (w : Fin 3 → ℂ) :
    Both X (diagonal w) Y (diagonal w) := by
  obtain ⟨p,q,hp,hq,a,b,c⟩ := cycle_phases e f g t
  let u := ![p, 1, star q]
  have hu (i : Fin 3) : Phase (u i) := by
    fin_cases i
    · exact hp
    · exact phase_one
    · exact hq.starred
  have r : u 0 * X 0 1 * star (u 1) = Y 0 1 := by simpa [u] using a
  have s : u 1 * X 1 2 * star (u 2) = Y 1 2 := by simpa [u, mul_comm] using b
  have v : u 2 * X 2 0 * star (u 0) = Y 2 0 := by
    change star q * X 2 0 * star p = _
    rw [mul_right_comm, c]
  apply both_phases X w u hu
  intro i j
  fin_cases i <;> fin_cases j
  · exact phase_diag (hu 0) (d 0)
  · exact r
  · exact edge_flip h k u 2 0 v
  · exact edge_flip h k u 0 1 r
  · exact phase_diag (hu 1) (d 1)
  · exact s
  · exact v
  · exact edge_flip h k u 1 2 s
  · exact phase_diag (hu 2) (d 2)

theorem of_edges {X Y : Mat 3} (h : X.IsHermitian) (k : Y.IsHermitian)
    (d : ∀ i, X i i = Y i i) (e : sq (X 0 1) = sq (Y 0 1))
    (f : sq (X 1 2) = sq (Y 1 2)) (g : sq (X 2 0) = sq (Y 2 0))
    (t : X.det = Y.det) (w : Fin 3 → ℂ) :
    Both X (diagonal w) Y (diagonal w) := by
  rw [det_cycle h, det_cycle k, d, d, d, e, f, g] at t
  have hc : sq (cycle X) = sq (cycle Y) := by simp only [cycle, sq_mul, e, f, g]
  rcases root_choice hc (add_left_cancel t) with a|a
  · exact same_cycle h k d e f g a w
  have tr := both_transpose X (diagonal w)
  rw [diagonal_transpose] at tr
  apply tr.trans
  refine same_cycle h.transpose k d ?_ ?_ ?_ ?_ w
  · exact (congrArg sq (h.apply 1 0).symm).trans ((sq_star _).trans e)
  · exact (congrArg sq (h.apply 2 1).symm).trans ((sq_star _).trans f)
  · exact (congrArg sq (h.apply 0 2).symm).trans ((sq_star _).trans g)
  · rw [← a]
    simp only [cycle, transpose_apply, star_mul, h.apply]
    ring

theorem edge_of_corner {n : ℕ} {X Y : Mat n} (h : X.IsHermitian) (k : Y.IsHermitian)
    (d : ∀ i, X i i = Y i i) {i j : Fin n}
    (e : corner X i j = corner Y i j) : sq (X i j) = sq (Y i j) := by
  rw [corner, corner, d, d] at e
  simp only [sq, h.apply, k.apply]
  exact sub_right_inj.mp e

theorem of_minors {X Y : Mat 3} (h : X.IsHermitian) (k : Y.IsHermitian)
    (d : ∀ i, X i i = Y i i) (e : corner X 0 1 = corner Y 0 1)
    (f : corner X 1 2 = corner Y 1 2) (g : corner X 2 0 = corner Y 2 0)
    (t : X.det = Y.det) (w : Fin 3 → ℂ) :
    Both X (diagonal w) Y (diagonal w) :=
  of_edges h k d (edge_of_corner h k d e) (edge_of_corner h k d f) (edge_of_corner h k d g) t w

theorem of_two {X Y : Mat 2} (h : X.IsHermitian) (k : Y.IsHermitian)
    (d : ∀ i, X i i = Y i i) (t : X.det = Y.det) (w : Fin 2 → ℂ) :
    Both X (diagonal w) Y (diagonal w) := by
  rw [det_fin_two, det_fin_two] at t
  obtain ⟨p,hp,a⟩ := sq_eq_phase (edge_of_corner h k d (i := 0) (j := 1) t)
  let u := ![p, 1]
  have r : u 0 * X 0 1 * star (u 1) = Y 0 1 := by simpa [u] using a
  apply both_phases X w u
  · intro i
    fin_cases i
    · exact hp
    · exact phase_one
  intro i j
  fin_cases i <;> fin_cases j
  · exact phase_diag hp (d 0)
  · exact r
  · exact edge_flip h k u 0 1 r
  · exact phase_diag phase_one (d 1)

end SpectralPairs
