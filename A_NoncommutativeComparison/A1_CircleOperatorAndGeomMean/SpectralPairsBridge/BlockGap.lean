import OneSide
noncomputable section
namespace SpectralPairs
open Matrix

def reduced {R : Type} [CommRing R] (u t s d z : R) :=
  z*(t*s-d*z)^2 + u*(t*s*d*z-t^3*d*z-s^3-3*(d*z)^2) +
    u^2*(t*s*d+3*d^2*z) - u^3*d^2

theorem zero_powers {r : ℝ} (hr : 0 < r) (ne : r ≠ 1) (P : Polynomial ℂ)
    (h : ∀ j : ℕ, Polynomial.eval ((r : ℂ)^j) P = 0) : Polynomial.eval 0 P = 0 := by
  have inj : Function.Injective (fun j : ℕ => (r : ℂ)^j) := by
    intro i j e
    have q : r^i = r^j := by simpa [← Complex.ofReal_pow] using e
    rcases lt_or_gt_of_ne ne with l|l
    · exact (pow_right_strictAnti₀ hr l).injective q
    · exact (pow_right_strictMono₀ l).injective q
  have eq : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨j,rfl⟩
    simpa using h j
  simp [eq]

def ratio (a b d k l z : ℂ) := reduced ((1+z)^2) (a+b*z) (d+k*z) l z

open Polynomial in
theorem low_end {r : ℝ} (hr : 0 < r) (ne : r ≠ 1) (a b d k l : ℂ)
    (h : ∀ j : ℕ, ratio a b d k l ((r : ℂ)^j) = 0) :
    -d^3+a*d*l-l^2 = 0 := by
  let P : Polynomial ℂ := reduced ((1+Polynomial.X)^2) (C a+C b*Polynomial.X)
    (C d+C k*Polynomial.X) (C l) Polynomial.X
  have e (x : ℂ) : eval x P = ratio a b d k l x := by
    simp [P, reduced, ratio]
  have q := zero_powers hr ne P (fun j => by rw [e, h])
  rw [e] at q
  simpa [ratio, reduced] using q

def reverseRatio {R : Type} [CommRing R] (u t s d z : R) :=
  z*(t*s-d*z)^2 + u*(t*s*d*z-t^3*d-s^3*z-3*(d*z)^2) +
    u^2*(t*s*d+3*d^2*z) - u^3*d^2

set_option maxHeartbeats 1800000 in
theorem high_end {r : ℝ} (hr : 0 < r) (ne : r ≠ 1) (a b d k l : ℂ)
    (h : ∀ j : ℕ, ratio a b d k l ((r : ℂ)^j) = 0) :
    -b^3*l+b*k*l-l^2 = 0 := by
  let P : Polynomial ℂ := reverseRatio ((1+Polynomial.X)^2) (Polynomial.C b+Polynomial.C a*Polynomial.X)
    (Polynomial.C k+Polynomial.C d*Polynomial.X) (Polynomial.C l) Polynomial.X
  let rev (z : ℂ) := reverseRatio ((1+z)^2) (b+a*z) (k+d*z) l z
  have e (x : ℂ) : Polynomial.eval x P = rev x := by
    simp [P, reverseRatio, rev]
  have q (z : ℂ) (hz : z ≠ 0) :
      ratio a b d k l z = z^6 * rev z⁻¹ := by
    unfold ratio rev reduced reverseRatio
    field_simp
    ring
  have tmp (j : ℕ) := h j
  have u := zero_powers (inv_pos.mpr hr) (by simpa using ne) P (fun j => by
    rw [e, Complex.ofReal_inv, inv_pow]
    have nz := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hr.ne')
    have v := tmp j
    rw [q _ nz] at v
    exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ nz))
  rw [e] at u
  simpa [rev, reverseRatio] using u

open Polynomial in
theorem same_end {r : ℝ} (hr : 0 < r) (ne : r ≠ 1) (a b d k l : ℂ)
    (h : ∀ j : ℕ, discr 4 1 (a+b*(r:ℂ)^j) (d+k*(r:ℂ)^j) (l*(r:ℂ)^j) = 0) :
    d^2*(a^2-4*d) = 0 := by
  let t := C a+C b*Polynomial.X
  let s := C d+C k*Polynomial.X
  let z := C l*Polynomial.X
  let P : Polynomial ℂ := (t*s-z)^2 + 4*(t*s*z-t^3*z-s^3-3*z^2) +
    4^2*(t*s*z+3*z^2)-4^3*z^2
  have e (x : ℂ) : eval x P = discr 4 1 (a+b*x) (d+k*x) (l*x) := by
    simp [P, t,s,z, discr]
  have q := zero_powers hr ne P (fun j => by rw [e, h])
  rw [e] at q
  unfold discr at q
  linear_combination q

theorem ratio_impossible {a b : ℂ} (ns : a+b ≠ 0)
    (ua : a ≠ 1) (ub : b ≠ 1) (nd : a+b-1 ≠ 0)
    (lo : -a^3 + (a+1)*a*(a+b-1) - (a+b-1)^2 = 0)
    (hi : -b^3*(a+b-1)+b*(a+2*b-1)*(a+b-1)-(a+b-1)^2 = 0) : False := by
  have la : a^2-a-b+1 = 0 := by
    apply (mul_eq_zero.mp (show (b-1)*(a^2-a-b+1) = 0 by linear_combination lo)).resolve_left
    exact sub_ne_zero.mpr ub
  have lb : b^2-b-a+1 = 0 := by
    apply (mul_eq_zero.mp (show (b-1)*(a+b-1)*(b^2-b-a+1) = 0 by linear_combination -hi)).resolve_left
    exact mul_ne_zero (sub_ne_zero.mpr ub) nd
  have q : a-b = 0 := (mul_eq_zero.mp (show (a+b)*(a-b) = 0 by
    linear_combination la-lb)).resolve_left ns
  have z : (a-1)^2 = 0 := by linear_combination la-q
  exact ua (sub_eq_zero.mp (sq_eq_zero_iff.mp z))

end SpectralPairs
