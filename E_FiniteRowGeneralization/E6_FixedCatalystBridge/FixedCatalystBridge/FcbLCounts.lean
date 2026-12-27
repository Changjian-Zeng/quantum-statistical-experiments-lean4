import CriticalBlockStructure

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a b n m : ℕ}

def reserve (b : ℕ) (j : Fin a) : ℕ := ((a - 1) * b) / a - j.val * b / a

theorem floor_small (b : ℕ) (j : Fin a) :
    j.val * b / a ≤ ((a - 1) * b) / a :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b (by omega))

theorem reserve_le (b : ℕ) (j : Fin a) : reserve b j ≤ b := by
  unfold reserve
  apply le_trans (Nat.sub_le _ _)
  have r := Nat.div_le_div_right (c := a) (Nat.mul_le_mul_right b (Nat.sub_le a 1))
  rwa [Nat.mul_comm a b, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt j.isLt)] at r

open scoped Fin.CommRing in
theorem phase_cycle (ha : 0 < a) (b n m : ℕ) :
    ∃ e : Equiv.Perm (Fin a), ∀ j : Fin a, ∃ d : ℕ,
      n + j.val = a*d + (e j).val ∧
      (a*m ≤ b*n → m + reserve b (e j) ≤ b*d + reserve b j) ∧
      (b*n ≤ a*m → b*d + reserve b j ≤ m + reserve b (e j)) := by
  let : NeZero a := ⟨ha.ne'⟩
  let e := Equiv.addRight (n : Fin a)
  refine ⟨e, fun j => ?_⟩
  let d := (j.val + n) / a
  have hj : n + j.val = a*d + (e j).val := by
    change n + j.val = a*d + (j + (n : Fin a)).val
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.add_comm n]
    exact (Nat.div_add_mod _ _).symm
  have q : (b*n + j.val*b)/a = b*d + (e j).val*b/a := by
    rw [show b*n + j.val*b = b*(n+j.val) by ring, hj,
      show b*(a*d+(e j).val) = a*(b*d)+(e j).val*b by ring, Nat.mul_add_div ha]
  have r := floor_small b j
  have s := floor_small b (e j)
  refine ⟨d, hj, ?_, ?_⟩
  · intro h
    have u := Nat.div_le_div_right (c := a) (Nat.add_le_add_right h (j.val*b))
    rw [Nat.mul_add_div ha, q] at u
    unfold reserve
    omega
  · intro h
    have u := Nat.div_le_div_right (c := a) (Nat.add_le_add_right h (j.val*b))
    rw [Nat.mul_add_div ha, q] at u
    unfold reserve
    omega

end FixedCatalystBridge
