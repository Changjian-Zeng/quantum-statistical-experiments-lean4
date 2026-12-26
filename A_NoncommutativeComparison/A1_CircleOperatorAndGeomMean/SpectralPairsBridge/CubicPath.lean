import RankedCubic
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

def triLine (a b c t r : ℝ) := a + t*b + t*r*c

theorem triLine_tendsto (a b c : ℝ) {t r : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => triLine a b c (t j) (r j)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a) |>.add (ht.mul_const b)).add
    ((ht.mul hr).mul_const c)
  simpa only [zero_mul,add_zero,triLine] using h

theorem dual_upper {a d g : ℝ} (ha : 0 < a) (hd : 0 < d) {x y z t r T S : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 a)) (hS : Tendsto S atTop (𝓝 d))
    (pt : ∀ j, 0 < t j) (pr : ∀ j, 0 < r j)
    (px : ∀ j, 0 < x j) (py : ∀ j, 0 < y j) (pz : ∀ j, 0 < z j)
    (xy : ∀ j, t j * y j ≤ x j) (yz : ∀ j, r j * z j ≤ y j)
    (h1 : ∀ j, T j = x j + t j * y j + t j * r j * z j)
    (h2 : ∀ j, S j = x j * y j + r j * (x j * z j) + r j * t j * (y j * z j))
    (h3 : ∀ j, g = x j * y j * z j) :
    ∀ᶠ j in atTop,
      upperCubic (T j) (t j * S j) (t j^2*r j*g) = x j ∧
      upperCubic (S j) (r j*g*T j) (r j^2*t j*g^2) = x j * y j := by
  have xz (j) : t j * r j * z j ≤ x j := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (yz j) (pt j).le).trans (xy j)
  apply Eventually.and
  · refine upper_of_rank (x := x) (y := fun j => t j * y j) (z := fun j => t j*r j*z j)
      (s := fun j => t j*S j) (d := fun j => t j^2*r j*g) ha hT ?_ h1 ?_ ?_
      (fun j => mul_pos (pt j) (py j)) (fun j => mul_pos (mul_pos (pt j) (pr j)) (pz j))
      xy xz
    · simpa only [zero_mul] using ht.mul hS
    · intro j; rw [h2]; ring
    · intro j; rw [h3 j]; ring
  · refine upper_of_rank (x := fun j => x j*y j) (y := fun j => r j*(x j*z j))
      (z := fun j => r j*t j*(y j*z j)) (s := fun j => r j*g*T j)
      (d := fun j => r j^2*t j*g^2) hd hS ?_ h2 ?_ ?_
      (fun j => mul_pos (pr j) (mul_pos (px j) (pz j)))
      (fun j => mul_pos (mul_pos (pr j) (pt j)) (mul_pos (py j) (pz j))) ?_ ?_
    · simpa only [zero_mul] using (hr.mul_const g).mul hT
    · intro j; rw [h1,h3 j]; ring
    · intro j; rw [h3 j]; ring
    · intro j; convert mul_le_mul_of_nonneg_left (yz j) (px j).le using 1; ring
    · intro j; convert mul_le_mul_of_nonneg_right (xz j) (py j).le using 1; ring

def topRank := rankIndex 3 0
def midRank := rankIndex 3 1
def endRank := rankIndex 3 2

def firstSlope (Z : Mat 3) :=
  triLine (Z topRank topRank).re (Z midRank midRank).re (Z endRank endRank).re

def secondSlope (Z : Mat 3) :=
  triLine (corner Z topRank midRank).re (corner Z endRank topRank).re
    (corner Z midRank endRank).re

variable {X : Mat 3} {b : Fin 3 → ℝ}

theorem ranked_corner_pos (p : Support A B X b) : 0 < (corner (normalized X b) topRank midRank).re := by
  let σ := rankIndex 3
  have h := (p.faithful.submatrix σ.injective).submatrix (Fin.castSucc_injective 2)
  have k : 0 < corner X topRank midRank := by
    have e := h.det_pos
    rw [det_fin_two] at e
    exact e
  have t : corner (normalized X b) topRank midRank =
      ((b topRank : ℂ)⁻¹ * (b midRank : ℂ)⁻¹) * corner X topRank midRank := by
    simp only [corner,normalized,diagonal_mul]; ring
  rw [t,← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (inv_pos.mpr (p.positive _)) (inv_pos.mpr (p.positive _)))
    (Complex.pos_iff.mp k).1

theorem ranked_order (p : Support A B X b) (j : ℕ) {i l : Fin 3} (il : i ≤ l) :
    let u := rankIndex 3 i
    let v := rankIndex 3 l
    (b v / b u)^j * atoms p j v ≤ atoms p j u := by
  dsimp only
  have h := pow_pos (p.positive (rankIndex 3 i)) j
  apply (mul_le_mul_iff_right₀ h).mp
  rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ h.ne', atoms, atoms, mul_div_cancel₀ _ h.ne',
    mul_div_cancel₀ _ (pow_pos (p.positive _) j).ne']
  exact roots_rank p _ il

theorem ranked_forms (p : Support A B X b) (j : ℕ) :
    let Z := normalized X b
    let t := (b midRank / b topRank)^j
    let r := (b endRank / b midRank)^j
    let x := atoms p j topRank
    let y := atoms p j midRank
    let z := atoms p j endRank
    firstSlope Z t r = x + t*y + t*r*z ∧
    secondSlope Z r t = x*y + r*(x*z) + r*t*(y*z) ∧
    Z.det.re = x*y*z := by
  dsimp only
  have h := pow_pos (p.positive topRank) j
  have l := pow_pos (p.positive midRank) j
  have f := normalized_trace p j
  rw [← Equiv.sum_comp (rankIndex 3),← Equiv.sum_comp (rankIndex 3) (fun i => b i ^ j * atoms p j i),
    Fin.sum_univ_three,Fin.sum_univ_three] at f
  have s := ranked_second p (rankIndex 3) j
  dsimp only at s
  have g := normalized_det p j
  rw [← Equiv.prod_comp (rankIndex 3),Fin.prod_univ_three] at g
  refine ⟨?_,?_,g⟩
  · apply mul_left_cancel₀ h.ne'
    simp only [firstSlope,triLine,div_pow,mul_add,← mul_assoc,mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ l.ne']
    exact f
  · simp only [secondSlope,triLine,div_pow]
    simp only [mul_pow] at s
    field_simp
    dsimp only [topRank,midRank,endRank] at *
    linear_combination s

end SpectralPairs
