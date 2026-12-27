import Mathlib

namespace MixtureScale

abbrev I := Set.Icc (0 : ℝ) 1
abbrev J := Set.Ioo (0 : ℝ) 1

def MidOrder (h : ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I,
    h b - h a ≤ h d - h c →
    h ((a+b)/2) - h a ≤ h ((c+d)/2) - h c ∧
    h b - h ((a+b)/2) ≤ h d - h ((c+d)/2)

def Flat (h : ℝ → ℝ) : Prop :=
  ∀ p ∈ I, ∀ x ∈ I, ∀ a ∈ I, ∀ b ∈ I, h a = h b →
    h ((1-p)*x+p*a) = h ((1-p)*x+p*b)

structure Laws (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ S, 0 ≤ x
  zero : 0 ∈ S
  one : 1 ∈ S
  add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S
  mem : ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S, M p x y ∈ S
  left : ∀ x ∈ S, ∀ y ∈ S, M 0 x y = x
  right : ∀ x ∈ S, ∀ y ∈ S, M 1 x y = y
  same : ∀ p ∈ I, ∀ x ∈ S, M p x x = x
  symm : ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S, M p x y = M (1-p) y x
  segment : ∀ p ∈ I, ∀ q ∈ I, ∀ r ∈ I, ∀ x ∈ S, ∀ y ∈ S,
    M p (M q x y) (M r x y) = M ((1-p)*q + p*r) x y
  shift : ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    M p (x+z) (y+z) = M p x y + z
  mono : ∀ p ∈ I, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≤ z → M p x y ≤ M p x z

end MixtureScale
