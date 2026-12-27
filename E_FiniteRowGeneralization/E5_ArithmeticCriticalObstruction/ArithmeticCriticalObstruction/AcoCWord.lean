import AcoCBase

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

def ones (x : Word n) : ℕ := ∑ i, if (x i).1 then 1 else 0

def tags (x : Word n) : ℕ := ∑ i, if (x i).2 then 1 else 0

theorem weight_eq (t : ℝ) (x : Word n) :
    weight t x = (ones x : ℝ) + t * tags x := by
  simp only [weight,pos,ones,tags,sum_add_distrib,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]

theorem spots_sum (x : Word n) :
    (spots x).card = ∑ i, if x i = special then 1 else 0 := by
  simp [sum_boole,spots]

theorem letter_counts (x : Word n) :
    ones x + (spots x).card ≤ n ∧ (spots x).card ≤ tags x ∧ tags x ≤ ones x + (spots x).card := by
  have h (a : Flag) :
      ((if a.1 then 1 else 0) + (if a = special then 1 else 0) : ℕ) ≤ 1 ∧
      ((if a = special then 1 else 0) : ℕ) ≤ (if a.2 then 1 else 0) ∧
      ((if a.2 then 1 else 0) : ℕ) ≤ (if a.1 then 1 else 0) + (if a = special then 1 else 0) := by
    rcases a with ⟨_ | _, _ | _⟩ <;> decide
  rw [spots_sum,ones,tags,← sum_add_distrib]
  exact ⟨(sum_le_sum (s := univ) (fun i _ => (h (x i)).1)).trans (by simp),
    sum_le_sum (fun i _ => (h (x i)).2.1),sum_le_sum (fun i _ => (h (x i)).2.2)⟩

theorem spots_le (x : Word n) : (spots x).card ≤ n :=
  (Nat.le_add_left _ _).trans (letter_counts x).1

theorem free_add (x : Word n) : free x + (spots x).card = n :=
  Nat.sub_add_cancel (spots_le x)

def packed (n a b : ℕ) : Word n := fun i => (decide (i.val < a), decide (i.val < b))

theorem prefix_sum {a : ℕ} (h : a ≤ n) :
    (∑ i : Fin n, if i.val < a then 1 else 0) = a := by
  rw [sum_boole,Nat.cast_id]
  refine Eq.trans ?_ (card_range a)
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ he => Fin.ext he
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨⟨j,hj'.trans_le h⟩,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩

theorem packed_counts {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ones (packed n a b) = a ∧ tags (packed n a b) = b ∧
      (spots (packed n a b)).card = b-a := by
  have hs : ∀ i : Fin n, ((if (packed n a b i) = special then 1 else 0) : ℕ) +
      (if i.val < min a b then 1 else 0) = (if i.val < b then 1 else 0) := by
    intro i
    simp [packed,special]
    split_ifs <;> omega
  rw [spots_sum]
  refine ⟨?_,?_,?_⟩
  · simpa only [ones,packed,decide_eq_true_eq] using prefix_sum ha
  · simpa only [tags,packed,decide_eq_true_eq] using prefix_sum hb
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hs i)
  rw [sum_add_distrib,prefix_sum ((min_le_left a b).trans ha),prefix_sum hb] at he
  omega

end ArithmeticCriticalObstruction
