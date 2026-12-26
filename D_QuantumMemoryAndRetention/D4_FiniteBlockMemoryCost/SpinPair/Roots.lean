import Borders

noncomputable section
namespace GroupDifference
open Finset

variable {m n : ℕ} {R : Fin m → Fin n → ℝ}

def rowRoot (R : Fin m → Fin n → ℝ) (i : Fin m) (z : Fin m × Fin n) : ℂ :=
  if i ≤ z.1 then (√(mixed R z.1 z.2) : ℝ) else 0

def colRoot (R : Fin m → Fin n → ℝ) (j : Fin n) (z : Fin m × Fin n) : ℂ :=
  if j ≤ z.2 then (√(mixed R z.1 z.2) : ℝ) else 0

theorem root_pair (d : ∀ u v, 0 ≤ mixed R u v) (i : Fin m) (j : Fin n) :
    ∑ z, star (rowRoot R i z) * colRoot R j z = (R i j : ℂ) := by
  rw [← sum_piece R i j,Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases l : i ≤ z.1 <;> by_cases r : j ≤ z.2 <;>
    simp [rowRoot,colRoot,piece,l,r,RCLike.star_def,← Complex.ofReal_mul,
      Real.mul_self_sqrt (d _ _)]

theorem row_norm [NeZero n] (d : ∀ u v, 0 ≤ mixed R u v) (i : Fin m) :
    ∑ z, ‖rowRoot R i z‖^2 = R i 0 := by
  rw [← sum_piece R i 0]
  refine sum_congr rfl fun z _ => ?_
  by_cases l : i ≤ z.1 <;>
    simp [rowRoot,piece,l,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (d _ _)]

theorem col_norm [NeZero m] (d : ∀ u v, 0 ≤ mixed R u v) (j : Fin n) :
    ∑ z, ‖colRoot R j z‖^2 = R 0 j := by
  rw [← sum_piece R 0 j]
  refine sum_congr rfl fun z _ => ?_
  by_cases r : j ≤ z.2 <;>
    simp [colRoot,piece,r,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (d _ _)]

end GroupDifference
