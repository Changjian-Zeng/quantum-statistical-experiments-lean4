import DoubleRoot

noncomputable section
namespace SpectralPairs
open Matrix

variable {n : ℕ} {X Y : Mat n} {b : Fin n → ℂ}

def twist (X : Mat n) (b : Fin n → ℂ) (j : ℕ) : Mat n :=
  diagonal (fun i => b i ^ j) * X

def Samples (X Y : Mat n) (b : Fin n → ℂ) (N : ℕ) : Prop :=
  ∀ j, N ≤ j → j ≤ N + 2 → (twist X b j).charpoly = (twist Y b j).charpoly

theorem trace_match (h : X.charpoly = Y.charpoly) : X.trace = Y.trace := by
  rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, h]

theorem det_match (h : X.charpoly = Y.charpoly) : X.det = Y.det := by
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h]

theorem Samples.det {N : ℕ} (h : Samples X Y b N) (hb : ∀ i, b i ≠ 0) :
    X.det = Y.det := by
  have e := det_match (h N le_rfl (by omega))
  simp only [twist, det_mul, det_diagonal] at e
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero N (hb i)) e

theorem split_two {a c x y u v : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (ac : a ≠ c)
    {N : ℕ} (e : ∀ j, N ≤ j → j ≤ N + 2 → a^j*x + c^j*y = a^j*u + c^j*v) :
    x = u ∧ y = v := by
  have r := e N le_rfl (by omega)
  have s := e (N+1) (by omega) (by omega)
  simp only [pow_succ] at s
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N ha) (sub_ne_zero.mpr ac))
    linear_combination s - c * r
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N hc) (sub_ne_zero.mpr ac))
    linear_combination a * r - s

theorem split_three {a b c x y z u v w : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    {N : ℕ} (e : ∀ j, N ≤ j → j ≤ N + 2 →
      a^j*x + b^j*y + c^j*z = a^j*u + b^j*v + c^j*w) : x = u ∧ y = v ∧ z = w := by
  have r := e N le_rfl (by omega)
  have s := e (N+1) (by omega) (by omega)
  have t := e (N+2) (by omega) le_rfl
  simp only [pow_succ] at s t
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N ha)
      (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ca.symm)))
    linear_combination t - (b+c) * s + b*c * r
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N hb)
      (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr bc)))
    linear_combination t - (a+c) * s + a*c * r
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N hc)
      (mul_ne_zero (sub_ne_zero.mpr ca) (sub_ne_zero.mpr bc.symm)))
    linear_combination t - (a+b) * s + a*b * r

def second (X : Mat 3) := corner X 0 1 + corner X 1 2 + corner X 2 0

theorem second_eval (X : Mat 3) :
    Polynomial.eval 1 X.charpoly = 1 - X.trace + second X - X.det := by
  rw [eval_charpoly, map_one, det_fin_three, trace_fin_three, det_fin_three]
  simp [second, corner]
  ring

theorem second_match {X Y : Mat 3} (e : X.charpoly = Y.charpoly) : second X = second Y := by
  have h := congrArg (Polynomial.eval (1 : ℂ)) e
  rw [second_eval, second_eval, trace_match e, det_match e] at h
  exact add_left_cancel (sub_left_inj.mp h)

theorem twist_second (X : Mat 3) (b : Fin 3 → ℂ) (j : ℕ) :
    second (twist X b j) = (b 0 * b 1)^j * corner X 0 1 +
      (b 1 * b 2)^j * corner X 1 2 + (b 2 * b 0)^j * corner X 2 0 := by
  simp only [second, corner, twist, diagonal_mul, mul_pow]
  ring

theorem simple_three {X Y : Mat 3} {b : Fin 3 → ℂ} {N : ℕ}
    (h : X.IsHermitian) (k : Y.IsHermitian) (e : Samples X Y b N)
    (hb : ∀ i, b i ≠ 0) (ab : b 0 ≠ b 1) (bc : b 1 ≠ b 2) (ca : b 2 ≠ b 0) :
    Both X (diagonal b) Y (diagonal b) := by
  have t := fun j l r => trace_match (e j l r)
  simp only [trace_fin_three, twist, diagonal_mul] at t
  obtain ⟨x,y,z⟩ := split_three (hb 0) (hb 1) (hb 2) ab bc ca t
  have s := fun j l r => second_match (e j l r)
  simp only [twist_second] at s
  obtain ⟨p,q,r⟩ := split_three (mul_ne_zero (hb 0) (hb 1)) (mul_ne_zero (hb 1) (hb 2))
    (mul_ne_zero (hb 2) (hb 0))
    (by rw [mul_comm]; exact fun a => ca (mul_left_cancel₀ (hb 1) a.symm))
    (by rw [mul_comm]; exact fun a => ab (mul_left_cancel₀ (hb 2) a.symm))
    (by rw [mul_comm]; exact fun a => bc (mul_left_cancel₀ (hb 0) a.symm)) s
  refine of_minors h k ?_ p q r (e.det hb) _
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact z

end SpectralPairs
