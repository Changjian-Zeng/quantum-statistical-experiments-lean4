import QuantumCommon.QubitWindowBound
import QuantumCommon.WindowLossLimit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real Filter Asymptotics
open scoped ComplexOrder MatrixOrder

variable (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X*Y ≠ Y*X)

include hX hY hne

theorem qubit_window_loss : windowLossBound X Y hx hy :=
  window_loss_bound_iff.mp (qubit_window_bound X Y hx hy hX hY hne)

theorem qubit_window_loss_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m k : ℕ}, m ≤ n → 1 ≤ k →
    ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
    spinOriginal X Y hx hy n m k ε →
      let d := (n:ℝ)-m
      let K := (k:ℝ)/C
      ((n:ℝ)^2 ≤ K^5 → (n:ℝ) ≤ K^2*(1+d)) ∧
      (K^5 ≤ (n:ℝ)^2 → (n:ℝ) ≤ K*(1+d)^3) ∧
      (K^5 ≤ (n:ℝ)^2 → 8*K ≤ n → (n:ℝ) ≤ 8*K*d^3) :=
  window_loss_finite (qubit_window_bound X Y hx hy hX hY hne)

theorem qubit_window_fixed_loss (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ {m j : ℕ}, m ≤ n → j ≤ k →
      ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
      spinOriginal X Y hx hy n m j ε → (n:ℝ) ≤ A*((n:ℝ)-m)^3 :=
  window_loss_fixed (qubit_window_bound X Y hx hy hX hY hne) k

theorem qubit_window_no_small (k : ℕ) (m : ℕ → ℕ)
    (hd : (fun n : ℕ => (n:ℝ)-m n) =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/3))) :
    ∀ᶠ n : ℕ in atTop, m n ≤ n → ∀ {j : ℕ}, j ≤ k →
      ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
      ¬ spinOriginal X Y hx hy n (m n) j ε :=
  window_loss_no_small (qubit_window_bound X Y hx hy hX hY hne) k m hd

end QuantumCommon
