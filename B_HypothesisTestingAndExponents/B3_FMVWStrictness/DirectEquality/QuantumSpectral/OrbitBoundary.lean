import QuantumSpectral.OrbitOptimal

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

/-- The inequality alone admits a one-point sample at every degree. In dimension
two it already fails the common quadratic representation at degree one. -/
theorem single_boundary :
    let U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ := fun _ => 1
    let w : Fin 1 → ℝ := fun _ => 1
    (∀ n, TableEval n U w 1) ∧ ¬ ExactSampling 1 U w := by
  intro U w
  have h (n : ℕ) : TableEval n U w 1 := by
    intro p _ X
    simp [U,w]
  refine ⟨h,fun ex => ?_⟩
  have t := (table_lower (U := U) (w := w) (fun _ => zero_le_one)
    (by simp [w]) zero_le_one (h 1) ex).1
  exact (by rw [Nat.multichoose_one_right]; decide : ¬ Nat.multichoose (2^2) 1 ≤ 1) t

/-- One fixed finite list cannot have both properties at unbounded degrees. -/
theorem list_obstruction (k : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin 2) ℂ)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {n : ℕ} (hn : k ≤ n) {C : ℝ} (hc : 0 ≤ C)
    (he : TableEval n U w C) : ¬ ExactSampling n U w := by
  intro ex
  have h := (table_lower hw ht hc he ex).1
  have l : ∀ j : ℕ, j < Nat.multichoose 4 j := by
    intro j
    induction j with
    | zero => simp
    | succ t ih =>
      have pos : ∀ a b : ℕ, 0 < Nat.multichoose (a+1) b := by
        intro a b
        induction b with
        | zero => simp
        | succ u hu =>
          rw [Nat.multichoose_succ_succ]
          omega
      have q := pos 2 (t+1)
      change _ < Nat.multichoose (3+1) (t+1)
      rw [Nat.multichoose_succ_succ]
      change 0 < Nat.multichoose 3 (t+1) at q
      change t+1 < Nat.multichoose 3 (t+1) + Nat.multichoose 4 t
      omega
  exact (l n).not_ge (h.trans hn)

end QuantumSpectral
