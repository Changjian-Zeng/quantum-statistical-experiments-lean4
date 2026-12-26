import Roots

noncomputable section
namespace GroupDifference
open Finset GroupSampling
open scoped InnerProductSpace

variable {m n : ℕ} [NeZero m] [NeZero n] {D E : Type}
  [Fintype D] [Nonempty D] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
  {G H : D → Type} [∀ d, Fintype (G d)] [∀ d, DecidableEq (G d)]
  [∀ d, Fintype (H d)] [∀ d, DecidableEq (H d)]
  (g : ∀ d, Fin m → G d) (h : ∀ d, Fin n → H d)
  (U : ∀ d, G d → E) (V : ∀ d, H d → E)
  {w : D → ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

def jointAverage (w : D → ℝ) (i : Fin m) (j : Fin n) : ℂ :=
  ∑ d, (w d : ℂ) * ⟪U d (g d i),V d (h d j)⟫_ℂ

def cornerWidth (R : Fin m → Fin n → ℝ) (r : ℝ) :=
  width g (fun i => R i 0 / r) + width h (fun j => R 0 j / r)

theorem sample_difference (d : ∀ i j, 0 ≤ mixed R i j)
    (a : ∀ i, 0 < R i 0) (b : ∀ j, 0 < R 0 j)
    {r : ℝ} (lo : R 0 0 ≤ r) (hi : r < 1)
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (e : ∀ i j, X i j = jointAverage g h U V w i j * R i j) :
    0 < 1-r ∧ Realizes E X r r (cornerWidth g h R r) := by
  have hr := (a 0).trans_le lo
  refine ⟨sub_pos.mpr hi,averaged_groups (rowRoot R) (colRoot R) g h U V
    (a := fun i => R i 0 / r) (b := fun j => R 0 j / r)
    (fun i => div_pos (a i) hr) ?_ (fun j => div_pos (b j) hr) ?_
    hr.le hr.le ?_ ?_ u v hw tot ?_⟩
  · intro i
    exact (div_le_one hr).mpr ((piece_antitone d (Fin.zero_le i) le_rfl).trans lo)
  · intro j
    exact (div_le_one hr).mpr ((piece_antitone d le_rfl (Fin.zero_le j)).trans lo)
  · intro i
    rw [row_norm d i]
    exact le_of_eq (by field_simp)
  · intro j
    rw [col_norm d j]
    exact le_of_eq (by field_simp)
  · intro i j
    rw [root_pair d i j]
    exact e i j

theorem ratio_groups (d : ∀ i j, 0 ≤ mixed R i j)
    (a : ∀ i, 0 < R i 0) (b : ∀ j, 0 < R 0 j) (hi : R 0 0 < 1)
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage g h U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage g h U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    0 < 1-r ∧ Realizes E X r r (cornerWidth g h R r) := by
  apply sample_difference g h U V d a b (le_max_right _ _) (max_lt (by norm_num) hi) u v hw tot
  intro i j
  rw [mul_comm]
  exact (div_eq_iff (nz i j)).mp (e i j)

theorem exp_gap {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.exp (-x)) :
    min 1 x / 2 ≤ 1 - max (1/2) y := by
  rw [Real.exp_neg] at hy
  have a : 0 < x+1 := by linarith
  have b : y ≤ 1 / (x+1) := hy.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le a (Real.add_one_le_exp x))
  rw [le_sub_comm,max_le_iff]
  constructor
  · linarith [min_le_left (1 : ℝ) x]
  refine b.trans ((div_le_iff₀ a).mpr ?_)
  rcases le_total 1 x with c|c
  · rw [min_eq_left c]
    linarith
  rw [min_eq_right c]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr c)]

theorem exp_groups (d : ∀ i j, 0 ≤ mixed R i j)
    (a : ∀ i, 0 < R i 0) (b : ∀ j, 0 < R 0 j)
    {x : ℝ} (hx : 0 < x) (bound : R 0 0 ≤ Real.exp (-x))
    (u : ∀ d, Contracting (g d) (U d)) (v : ∀ d, Contracting (h d) (V d))
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage g h U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage g h U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    min 1 x / 2 ≤ 1-r ∧ Realizes E X r r (cornerWidth g h R r) := by
  have hi : R 0 0 < 1 := bound.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  exact ⟨exp_gap hx.le bound,(ratio_groups g h U V d a b hi u v hw tot nz e).2⟩

end GroupDifference
