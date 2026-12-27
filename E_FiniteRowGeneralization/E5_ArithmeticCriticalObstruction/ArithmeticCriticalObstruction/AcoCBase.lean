import Mathlib


namespace ArithmeticCriticalObstruction
open Finset

abbrev Flag := Bool × Bool

abbrev Word (n : ℕ) := Fin n → Flag

def pos (t : ℝ) (x : Flag) : ℝ :=
  (if x.1 then 1 else 0) + (if x.2 then t else 0)

def special : Flag := (false,true)

def spots {n : ℕ} (x : Word n) : Finset (Fin n) :=
  univ.filter (fun i => x i = special)

def free {n : ℕ} (x : Word n) : ℕ := n - (spots x).card

def weight {n : ℕ} (t : ℝ) (x : Word n) : ℝ := ∑ i, pos t (x i)

def feasible (p q n : ℕ) : Prop := ∀ k ≤ n, 2*k ≤ n+(p+q)*(k/q)

def residue (p q n : ℕ) : Prop :=
  1 ≤ n/q ∧ q ≤ (n/q-1)*p + 2 + n%q ∧ n%q ≤ (n/q)*p

def gamma : ℝ := (0.5:ℝ) ^ 384

theorem gamma_eq : gamma = (2:ℝ)⁻¹ ^ 384 := by
  unfold gamma
  congr 1
  norm_num

attribute [irreducible] gamma

def retention {n : ℕ} (x : Word n) (s : Finset (Fin n)) : ℝ :=
  gamma^s.card * (1-gamma)^((spots x).card-s.card)

end ArithmeticCriticalObstruction
