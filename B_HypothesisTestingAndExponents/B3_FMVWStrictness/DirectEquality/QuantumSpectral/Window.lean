import QuantumSpectral.Basic

noncomputable section
namespace QuantumSpectral
open Filter

def Occ (often : Bool) (p : ℕ → Prop) : Prop :=
  if often then (∃ᶠ n in atTop, p n) else (∀ᶠ n in atTop, p n)

def scale (x : ℝ) (n : ℕ) : ℝ := Real.exp ((n : ℝ) * x)

def Fits (often : Bool) (d r : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∃ u > d, ∃ v > r, Occ often (fun n => scale u n * a n ≤ 1) ∧
    ∀ᶠ n in atTop, scale v n * b n ≤ 1

def Rows {I J : Type} (often : Bool) (d r : ℝ) (a : ℕ → I → ℝ) (b : ℕ → J → ℝ) : Prop :=
  ∃ u > d, ∃ v > r, Occ often (fun n => ∀ i, scale u n * a n i ≤ 1) ∧
    ∀ᶠ n in atTop, ∀ j, scale v n * b n j ≤ 1

theorem scale_pos (x : ℝ) (n : ℕ) : 0 < scale x n := Real.exp_pos _

theorem Occ.and_eventually {o : Bool} {p q : ℕ → Prop}
    (hp : Occ o p) (hq : ∀ᶠ n in atTop, q n) : Occ o (fun n => p n ∧ q n) := by
  cases o
  · exact Filter.Eventually.and hp hq
  · exact Filter.Frequently.and_eventually hp hq

theorem Occ.mono {o : Bool} {p q : ℕ → Prop}
    (hp : Occ o p) (h : ∀ n, p n → q n) : Occ o q := by
  cases o
  · exact Filter.Eventually.mono hp h
  · exact Filter.Frequently.mono hp h

end QuantumSpectral
