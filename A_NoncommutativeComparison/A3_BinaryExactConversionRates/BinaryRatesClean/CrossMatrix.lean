import Mathlib
import ComplexCross

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} {q : (D → ℂ) → ℝ}

variable [Fintype D] [DecidableEq D]
def crossMat (q : (D → ℂ) → ℝ) : Matrix D D ℂ :=
  Matrix.of fun i j => cross q (Pi.single i 1) (Pi.single j 1)

omit [Fintype D] in
theorem cross_herm (h : SquareLaw q) : (crossMat q).IsHermitian := by
  ext i j
  exact cross_swap h _ _

theorem cross_expand (h : SquareLaw q) (x y : D → ℂ) :
    cross q x y = ∑ i, star (x i) * cross q (Pi.single i 1) y := by
  let f : (D → ℂ) →+ ℂ := AddMonoidHom.mk' (fun v => cross q v y) (fun a b => cross_sum h a b y)
  have e : ∑ i, x i • (Pi.single i (1:ℂ) : D → ℂ) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change f x = _
  rw [← e, map_sum, e]
  exact Finset.sum_congr rfl fun i _ => cross_mul h _ _ _

theorem cross_value (h : SquareLaw q) (x y : D → ℂ) :
    star x ⬝ᵥ (crossMat q *ᵥ y) = cross q x y := by
  rw [cross_expand h x]
  refine Finset.sum_congr rfl fun i _ => congrArg (star (x i) * ·) ?_
  rw [← cross_swap h _ y,cross_expand h y, star_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [star_mul,star_star,cross_swap h]
    rfl

theorem cross_pos (h : SquareLaw q) (p : ∀ x, x ≠ 0 → 0 < q x) :
    (crossMat q).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (cross_herm h)
  intro x n
  rw [cross_value h, Complex.pos_iff,cross_diag h]
  refine ⟨p x n,?_⟩
  have r := congrArg Complex.im (cross_swap h x x)
  rw [Complex.star_def,Complex.conj_im] at r
  linarith

end CircleRead
#print axioms CircleRead.crossMat
#print axioms CircleRead.cross_herm
#print axioms CircleRead.cross_expand
#print axioms CircleRead.cross_value
#print axioms CircleRead.cross_pos
