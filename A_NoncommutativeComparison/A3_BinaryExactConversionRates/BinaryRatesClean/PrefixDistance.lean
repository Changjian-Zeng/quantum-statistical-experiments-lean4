import TraceConclusion

noncomputable section
namespace ExteriorPowers

variable {d : ℕ} {x y : Fin d → ℝ}

def initial (x : Fin d → ℝ) (k : ℕ) (h : k ≤ d) : ℝ :=
  ∏ i : Fin k, x (Fin.castLE h i)

theorem initial_pos (px : ∀ i, 0 < x i) (k : ℕ) (hk : k ≤ d) :
    0 < initial x k hk :=
  Finset.prod_pos fun i _ => px (Fin.castLE hk i)

theorem initial_step (x : Fin d → ℝ) (i : Fin d) :
    initial x (i.val + 1) i.isLt = initial x i.val i.isLt.le * x i := by
  unfold initial
  rw [Fin.prod_univ_castSucc]
  rfl

theorem initial_distance (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) {δ : ℝ}
    (h : ∀ k (hk : k ≤ d), |Real.log (initial x k hk) - Real.log (initial y k hk)| ≤ δ)
    (i : Fin d) : |Real.log (x i) - Real.log (y i)| ≤ 2 * δ := by
  have a := h i.val i.isLt.le
  have b := h (i.val + 1) i.isLt
  rw [initial_step x i, initial_step y i,
    Real.log_mul (initial_pos px _ _).ne' (px i).ne',
    Real.log_mul (initial_pos py _ _).ne' (py i).ne'] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end ExteriorPowers

#print axioms ExteriorPowers.initial
#print axioms ExteriorPowers.initial_pos
#print axioms ExteriorPowers.initial_step
#print axioms ExteriorPowers.initial_distance
