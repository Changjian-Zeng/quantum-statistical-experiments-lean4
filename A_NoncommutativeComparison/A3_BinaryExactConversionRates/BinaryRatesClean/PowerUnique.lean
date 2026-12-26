import SimplePacket

noncomputable section
namespace TraceStates
open SingleSign Polynomial

theorem newton_series_eq {E F : Polynomial ℂ} {c d : ℕ → ℂ}
    (a : NewtonData E c) (b : NewtonData F d) (e : E.coeff 0 = F.coeff 0)
    (h : ∀ n, c (n+1) = d (n+1)) : E = F := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact e
    | succ n =>
      apply mul_left_cancel₀ (show (n:ℂ) + 1 ≠ 0 by exact_mod_cast (Nat.succ_ne_zero n))
      rw [a n, b n]
      apply Finset.sum_congr rfl
      intro k _
      rw [h k, ih (n-k) (by omega)]

theorem powers_unique {D : Type} [Fintype D] [DecidableEq D] {x y : D → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (h : ∀ n : ℕ, ∑ i, (x i : ℂ)^(n+1) = ∑ i, (y i : ℂ)^(n+1)) :
    ∃ e : D ≃ D, ∀ i, x i = y (e i) := by
  exact parameters_unique px py
    (newton_series_eq (newton_product (fun i => (x i : ℂ)))
      (newton_product (fun i => (y i : ℂ)))
      ((newton_constant _).trans (newton_constant _).symm) h)

end TraceStates

#print axioms TraceStates.newton_series_eq
#print axioms TraceStates.powers_unique
