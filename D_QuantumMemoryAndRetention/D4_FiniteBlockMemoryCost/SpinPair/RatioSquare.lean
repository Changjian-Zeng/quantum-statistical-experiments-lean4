import UnitSteps

noncomputable section
namespace RatioSquare
open Set UnitSteps

variable {R X Y Z : ℝ → ℝ → ℝ} {a b c ε : ℝ}

def Control (R X Y Z : ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    0 < R x y ∧ HasDerivAt (fun t => R t y) (X x y) x ∧
    HasDerivAt (R x) (Y x y) y ∧ HasDerivAt (X x) (Z x y) y ∧
    a * R x y ≤ X x y ∧ X x y ≤ b * R x y ∧
    a * R x y ≤ Y x y ∧ Y x y ≤ b * R x y ∧ c * R x y ≤ Z x y

theorem range (ctrl : Control R X Y Z a b c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (small : b ≤ 1/4)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    R 1 1 / 2 ≤ R x y ∧ R x y ≤ R 1 1 := by
  have ax := cell_bounds (f := fun t => R t y) (v := fun t => X t y)
    (fun t h => (ctrl t h y hy).2.1) (fun t h => (ctrl t h y hy).1)
    (fun t h => (mul_nonneg ha (ctrl t h y hy).1.le).trans (ctrl t h y hy).2.2.2.2.1)
    (fun t h => (ctrl t h y hy).2.2.2.2.2.1) hb hx
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ay := cell_bounds (f := R 1) (v := Y 1)
    (fun t h => (ctrl 1 h1 t h).2.2.1) (fun t h => (ctrl 1 h1 t h).1)
    (fun t h => (mul_nonneg ha (ctrl 1 h1 t h).1.le).trans (ctrl 1 h1 t h).2.2.2.2.2.2.1)
    (fun t h => (ctrl 1 h1 t h).2.2.2.2.2.2.2.1) hb hy
  refine ⟨?_, ax.1.trans ay.1⟩
  have h := mul_le_mul_of_nonneg_right small (ctrl 1 h1 1 h1).1.le
  linarith only [ax.2, ay.2, h, mul_le_mul_of_nonneg_left ay.1 hb]

theorem lower (ctrl : Control R X Y Z a b c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (small : b ≤ 1/4) (hc : 0 ≤ c) :
    a * (R 1 1 / 2) ≤ R 1 1 - R 0 1 ∧
    a * (R 1 1 / 2) ≤ R 1 1 - R 1 0 ∧
    c * (R 1 1 / 2) ≤ R 1 1 - R 0 1 - R 1 0 + R 0 0 := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have r := range ctrl ha hb small
  exact ⟨unit_step (f := fun t => R t 1) (v := fun t => X t 1)
      (fun t h => (ctrl t h 1 h1).2.1) (fun t h =>
      (mul_le_mul_of_nonneg_left (r t h 1 h1).1 ha).trans (ctrl t h 1 h1).2.2.2.2.1),
    unit_step (f := R 1) (v := Y 1)
      (fun t h => (ctrl 1 h1 t h).2.2.1) (fun t h =>
      (mul_le_mul_of_nonneg_left (r 1 h1 t h).1 ha).trans (ctrl 1 h1 t h).2.2.2.2.2.2.1),
    square_step (R := R) (X := X) (Z := Z)
      (fun x hx y hy => (ctrl x hx y hy).2.1)
      (fun x hx y hy => (ctrl x hx y hy).2.2.2.1)
      (fun x hx y hy => (mul_le_mul_of_nonneg_left (r x hx y hy).1 hc).trans
        (ctrl x hx y hy).2.2.2.2.2.2.2.2)⟩

theorem corners (ctrl : Control R X Y Z a b c) (he : 0 ≤ ε)
    (hb : 0 ≤ b) (small : b ≤ 1/4)
    (ax : 4 * ε < a) (az : 8 * ε < c)
    {u v w z : ℝ}
    (eu : |u - R 1 1| ≤ ε * R 1 1) (ev : |v - R 0 1| ≤ ε * R 0 1)
    (ew : |w - R 1 0| ≤ ε * R 1 0) (ez : |z - R 0 0| ≤ ε * R 0 0) :
    v < u ∧ w < u ∧ 0 < u - v - w + z := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha : 0 ≤ a := by linarith
  have r := range ctrl ha hb small
  have p := (ctrl 1 h1 1 h1).1
  have ex := mul_lt_mul_of_pos_right ax p
  have ec := mul_lt_mul_of_pos_right az p
  have U := (abs_le.mp eu).1
  have V := (abs_le.mp (ev.trans (mul_le_mul_of_nonneg_left (r 0 h0 1 h1).2 he))).2
  have W := (abs_le.mp (ew.trans (mul_le_mul_of_nonneg_left (r 1 h1 0 h0).2 he))).2
  have T := (abs_le.mp (ez.trans (mul_le_mul_of_nonneg_left (r 0 h0 0 h0).2 he))).1
  obtain ⟨L, M, N⟩ := lower ctrl ha hb small (by linarith)
  exact ⟨by linarith only [ex,U,V,L], by linarith only [ex,U,W,M],
    by linarith only [ec,U,V,W,T,N]⟩

end RatioSquare
