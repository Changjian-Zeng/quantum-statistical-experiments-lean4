import QuantumSpectral.ShearData
import QuantumSpectral.LowerTail
import ZeroInterDuality.SymmetricCompression
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Binary words indexed by subsets and the action of a tensor shear on a symmetric row. -/
noncomputable section
namespace QuantumSpectral
open Matrix Finset ZeroInterDuality

def rowJet (D l : ℕ) (q : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (D+1), q j * (j.choose l : ℂ) * z^(j-l)

def subsetWord (n : ℕ) : Finset (Fin n) ≃ Fin (2^n) :=
  Equiv.trans
    (show Finset (Fin n) ≃ (Fin n → Fin 2) from
      { toFun := fun s i => if i ∈ s then 1 else 0
        invFun := fun b => univ.filter fun i => b i = 1
        left_inv := by intro s; ext i; simp
        right_inv := by
          intro b
          funext i
          simp only [mem_filter, mem_univ, true_and]
          generalize b i = c
          fin_cases c <;> simp })
    (tupleEquivPow 2 n).symm

def shearRow (n D : ℕ) (q : ℕ → ℂ) (x : Fin (2^n)) : ℂ :=
  let j := ((subsetWord n).symm x).card
  if j ≤ D then q j / n.choose j else 0

variable {n D : ℕ}

theorem shear_row_entry (q : ℕ → ℂ) (s : Finset (Fin n)) :
    shearRow n D q (subsetWord n s) =
      if s.card ≤ D then q s.card / n.choose s.card else 0 := by
  simp [shearRow]

theorem shear_matrix_entry (z : ℂ) (s t : Finset (Fin n)) :
    matTensorPow (shear z) n (subsetWord n s) (subsetWord n t) =
      if t ⊆ s then z^(s.card-t.card) else 0 := by
  let b (u : Finset (Fin n)) (i : Fin n) : Fin 2 := if i ∈ u then 1 else 0
  change matTensorPow (shear z) n ((tupleEquivPow 2 n).symm (b s))
    ((tupleEquivPow 2 n).symm (b t)) = _
  rw [matTensorPow_apply_tuple]
  split_ifs with h
  · calc
      _ = ∏ i : Fin n, if i ∈ s \ t then z else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hit : i ∈ t
        · simp [b,hit,h hit,shear]
        · by_cases his : i ∈ s <;> simp [b,hit,his,shear]
      _ = _ := by
        rw [← prod_filter, show {i ∈ (univ : Finset (Fin n)) | i ∈ s \ t} = s \ t by ext i; simp,
          prod_const, card_sdiff_of_subset h]
  · obtain ⟨i,hit,his⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [b,hit,his,shear])

theorem subset_sum {M : Type} [AddCommMonoid M] (f : Fin (2^n) → M) :
    ∑ x, f x = ∑ j ∈ range (n+1), ∑ s ∈ powersetCard j (univ : Finset (Fin n)),
      f (subsetWord n s) := by
  simpa using (((subsetWord n).sum_comp f).symm.trans
    (by simpa using (sum_powerset (univ : Finset (Fin n)) (fun s => f (subsetWord n s))) :
      _ = ∑ j ∈ range (n+1), ∑ s ∈ powersetCard j (univ : Finset (Fin n)),
        f (subsetWord n s)))

theorem shear_row_layer (q : ℕ → ℂ) (z : ℂ) (t : Finset (Fin n)) (j : ℕ) (hj : j ≤ n) :
    (∑ s ∈ powersetCard j (univ : Finset (Fin n)),
      shearRow n D q (subsetWord n s) *
      matTensorPow (shear z) n (subsetWord n s) (subsetWord n t)) =
    if j ≤ D then q j * (j.choose t.card : ℂ) * z^(j-t.card) / n.choose t.card else 0 := by
  by_cases hd : j ≤ D
  · rw [ite_eq_left hd]
    by_cases ht : t.card ≤ j
    · calc
        _ = ∑ s ∈ (powersetCard j (univ : Finset (Fin n))).filter (t ⊆ ·),
            q j / n.choose j * z^(j-t.card) := by
          rw [sum_filter]
          refine sum_congr rfl fun s hs => ?_
          rw [shear_row_entry, shear_matrix_entry, (mem_powersetCard.mp hs).2, ite_eq_left hd]
          split_ifs <;> simp
        _ = _ := by
          rw [sum_const, card_filter_powersetCard_subset t _ j (subset_univ t) ht,
            card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h := choose_coeff ht hj
          calc
            _ = q j * (((n-t.card).choose (j-t.card) : ℂ) / n.choose j) * z^(j-t.card) := by ring
            _ = _ := by rw [h]; ring
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht), Nat.cast_zero, mul_zero, zero_mul, zero_div]
      refine sum_eq_zero fun s hs => ?_
      have no : ¬t ⊆ s := fun h => ht ((card_le_card h).trans_eq (mem_powersetCard.mp hs).2)
      rw [shear_matrix_entry, ite_eq_right no, mul_zero]
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun s hs => ?_
    rw [shear_row_entry, (mem_powersetCard.mp hs).2, ite_eq_right hd, zero_mul]

theorem shear_row_mul (hd : D ≤ n) (q : ℕ → ℂ) (z : ℂ) (t : Finset (Fin n)) :
    (shearRow n D q ᵥ* matTensorPow (shear z) n) (subsetWord n t) =
      rowJet D t.card q z / n.choose t.card := by
  rw [vecMul, dotProduct, subset_sum, rowJet, Finset.sum_div]
  have eq := sum_congr (rfl : range (n+1) = range (n+1))
    (fun j hj => shear_row_layer (D:=D) q z t j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [eq, ← sum_filter]
  have sets : {j ∈ range (n+1) | j ≤ D} = range (D+1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [sets]

end QuantumSpectral
