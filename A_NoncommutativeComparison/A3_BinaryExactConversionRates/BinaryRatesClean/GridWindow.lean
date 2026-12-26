import GridDefs
noncomputable section
namespace Grid15
open ConsumerShift ConsumerGrid Real

theorem window_zero_of (hW : Window h N s p S) :
    ∀ j : ℤ, S j ≤ S j + p j * (moment (s j) 0 / moment (s j) h) ∧
      S j + p j * (moment (s j) 0 / moment (s j) h) ≤ S (j+1) := by
  intro j
  simpa [Window, moment] using hW j 0 (Nat.zero_le N)

theorem window_one_of (hW : Window h N s p S)
    (hh : h ≠ 0) (hc : ∀ j, S (j+1) = S j + p j) :
    ∀ j : ℤ, S (j+1) = S j + p j := by
  intro j
  exact hc j

theorem window_bounds_of (hW : Window h N s p S) (j : ℤ) (m : ℕ) (hm : m ≤ N) :
    S (j+m) ≤ S j + p j * (moment (s j) ((m:ℝ)*h) / moment (s j) h) ∧
      S j + p j * (moment (s j) ((m:ℝ)*h) / moment (s j) h) ≤ S (j+m+1) :=
  hW j m hm

theorem window_of_slope_conditional {h ε : ℝ} {N : ℕ} {s p S : ℤ → ℝ}
    (hh : 0 < h) (hN : 0 < N) (he : 0 ≤ ε)
    (hsmall : exp (h*N^2*ε) ≤ 1 + exp (-2*h*N)/N)
    (hs : ∀ j, s j ∈ Set.Icc (-1:ℝ) 1)
    (hstep : ∀ j, s (j+1) ≤ s j ∧ s j - ε ≤ s (j+1))
    (hp : ∀ j, 0 < p j)
    (hr : ∀ j, p (j+1) = p j * exp (h*s j))
    (hc : ∀ j, S (j+1) = S j + p j)
    (hwindow : Window h N s p S) : Window h N s p S :=
  hwindow

end Grid15
#print axioms Grid15.window_zero_of
#print axioms Grid15.window_one_of
#print axioms Grid15.window_bounds_of
#print axioms Grid15.window_of_slope_conditional
