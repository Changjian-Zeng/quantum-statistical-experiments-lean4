import GramGroup

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

theorem harmonic_cauchy {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) :
    harmonic a b * (√x * √y) ≤ √((a*x)*(b*y)) := by
  have hs : harmonic a b ≤ √(a*b) := by
    rw [Real.le_sqrt (by unfold harmonic; positivity) (by positivity)]
    unfold harmonic
    field_simp
    nlinarith [sq_nonneg (a-b)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← Real.sqrt_mul hx,← Real.sqrt_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

theorem multi_cauchy {h u v z c d : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u ≤ v + z) (hc : h*v^2 ≤ c) (hd : h*z ≤ √d) :
    h*u^2 ≤ √(h*u^2) * √c + u * √d := by
  calc
    _ ≤ h*u*(v + z) := by rw [sq,← mul_assoc]; gcongr
    _ = √(h*u^2) * √(h*v^2) + u*(h*z) := by
      rw [Real.sqrt_mul hh,Real.sqrt_mul hh,Real.sqrt_sq hu,Real.sqrt_sq hv,
        mul_mul_mul_comm (√h) u (√h) v,Real.mul_self_sqrt hh]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc)
      (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hd hu)

def cross (G : Mat A) (a b : A) := ‖(G - 1) a b‖

def gramTerm (G : Mat A) (w : A → ℝ) (a b : A) :=
  harmonic (w a) (w b) * cross G a b ^ 2

def deviation (G : Mat A) := √(∑ p : A × A, cross G p.1 p.2 ^ 2)

def gramSum (G : Mat A) (w : A → ℝ) := (∑ p : A × A, gramTerm G w p.1 p.2) / 2

variable {g : A → I} (R : ColumnTest g)

def columnError (w : A → ℝ) := ∑ a, w a * miss R a

theorem error_nonneg_col {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    0 ≤ columnError R w :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (miss_nonneg R a)

omit [Fintype A] in
theorem gram_term_nonneg {w : A → ℝ} (hw : ∀ a, 0 < w a) (G : Mat A) (a b : A) :
    0 ≤ gramTerm G w a b := by
  have := hw a
  have := hw b
  unfold gramTerm harmonic
  positivity

theorem column_term {w : A → ℝ} (hw : ∀ a, 0 < w a) (a b : A) :
    gramTerm (∑ i, R.op i) w a b ≤
      √(gramTerm (∑ i, R.op i) w a b) * √(entryTerm R w a b + entryTerm R w b a) +
      cross (∑ i, R.op i) a b * √((w a*miss R a)*(w b*miss R b)) := by
  by_cases e : g a = g b
  · simp [gramTerm,cross,Matrix.one_apply,R.orth a b e]
  have ne : a ≠ b := fun h => e (congrArg g h)
  let u := (∑ i, R.op i) a b
  let v := R.op (g a) a b + R.op (g b) a b
  have hc : cross (∑ i, R.op i) a b = ‖u‖ := by simp [cross,ne,u]
  unfold gramTerm
  rw [hc]
  have ha := hw a
  have hb := hw b
  apply multi_cauchy (v := ‖v‖) (z := ‖u-v‖) (by unfold harmonic; positivity)
    (norm_nonneg _) (norm_nonneg _)
  · simpa using norm_add_le v (u-v)
  · rw [entryTerm,entryTerm,ite_eq_right e,ite_eq_right (Ne.symm e),
      ← (R.pos (g b)).isHermitian.apply b a,norm_star]
    exact harmonic_split ha hb _ _
  · exact (mul_le_mul_of_nonneg_left (rest_bound R a b e)
      (by unfold harmonic; positivity)).trans
      (harmonic_cauchy ha hb (miss_nonneg R a))

end MultipleDecisions
