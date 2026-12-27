import AcoCTail

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

abbrev Kept (n : ℕ) := Word n × Finset (Fin n)

def jointMass (j : Kept n) : ℝ :=
  if j.2 ⊆ spots j.1 then retention j.1 j.2 else 0

def keepSize (j : Kept n) : ℕ := j.2.card

theorem joint_nonneg (j : Kept n) : 0 ≤ jointMass j := by
  unfold jointMass
  split
  · exact retention_nonneg _ _
  exact le_rfl

theorem joint_all (x : Word n) (f : Finset (Fin n) → ℝ) :
    (∑ s : Finset (Fin n), if s ⊆ spots x then f s else 0) =
      ∑ s ∈ (spots x).powerset, f s := by
  have he : (univ.filter (fun s : Finset (Fin n) => s ⊆ spots x)) = (spots x).powerset := by
    ext s
    simp
  rw [← sum_filter,he]

theorem joint_total (S : Finset (Word n)) :
    (∑ _i ∈ S, (1:ℝ)) = ∑ j ∈ S ×ˢ (univ : Finset (Finset (Fin n))), jointMass j := by
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp only [jointMass]
  rw [joint_all,retention_sum]

theorem joint_tail (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    (l : ℕ) (hl : 0 < l) :
    (∑ j ∈ S ×ˢ (univ : Finset (Finset (Fin n))) with l ≤ keepSize j, jointMass j) ≤
      ∑ i ∈ S with l ≤ free i, (1:ℝ) := by
  rw [sum_filter,sum_product,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (le_of_eq ?_) (tail_dominance hq hlo hhi hf S hs l hl)
  refine sum_congr rfl fun x _ => ?_
  rw [← joint_all]
  refine sum_congr rfl fun s _ => ?_
  simp only [keepSize,jointMass]
  split_ifs <;> rfl

end ArithmeticCriticalObstruction
