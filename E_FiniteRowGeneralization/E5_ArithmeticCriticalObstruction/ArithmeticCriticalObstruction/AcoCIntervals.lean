import AcoCJoint
import AcoCTransport

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

scoped notation "intervals" => (fun {m : ℕ} (S : Finset (Word m)) (i : Word m) (j : Kept m) =>
  cutLen (prior S (key free) (fun _ => (1:ℝ)) i)
    (prior S (key free) (fun _ => (1:ℝ)) i + 1)
    (prior (Finset.product S univ) (key keepSize) jointMass j)
    (prior (Finset.product S univ) (key keepSize) jointMass j + jointMass j))

theorem intervals_nonneg (S : Finset (Word n)) (i : Word n) (j : Kept n) :
    0 ≤ intervals S i j := le_max_left _ _

theorem intervals_row (S : Finset (Word n)) {x : Word n} (hx : x ∈ S) :
    ∑ y ∈ S, ∑ s, intervals S x (y,s) = 1 := by
  rw [← sum_product']
  exact cut_balance S (S ×ˢ univ) free keepSize (fun _ => 1) jointMass
    (fun _ => zero_le_one) joint_nonneg (joint_total S) hx

theorem intervals_col (S : Finset (Word n)) {y : Word n} (hy : y ∈ S) (s : Finset (Fin n)) :
    ∑ x ∈ S, intervals S x (y,s) = jointMass (y,s) := by
  dsimp only
  conv_lhs => arg 2; ext x; rw [cut_swap]
  exact cut_balance (S ×ˢ univ) S keepSize free jointMass (fun _ => 1)
    joint_nonneg (fun _ => zero_le_one) (joint_total S).symm (mem_product.mpr ⟨hy,mem_univ _⟩)

theorem intervals_support (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    {x y : Word n} {s : Finset (Fin n)} (hx : x ∈ S) (hy : y ∈ S)
    (h : intervals S x (y,s) ≠ 0) : s ⊆ spots y ∧ s.card ≤ free x := by
  have ha : intervals S x (y,s) ≤ jointMass (y,s) := by
    rw [← intervals_col S hy]
    exact single_le_sum (f := fun i => intervals S i (y,s))
      (fun i _ => intervals_nonneg _ i _) hx
  constructor
  · by_contra h'
    have hz : jointMass (y,s) = 0 := ite_eq_right h'
    exact h (le_antisymm (ha.trans hz.le) (intervals_nonneg _ _ _))
  by_contra! hl
  exact h (cut_order S (S ×ˢ univ) free keepSize (fun _ => 1) jointMass
    (fun _ => zero_le_one) joint_nonneg (joint_total S) (joint_tail hq hlo hhi hf S hs)
    (j := (y,s)) hx hl)

end ArithmeticCriticalObstruction
