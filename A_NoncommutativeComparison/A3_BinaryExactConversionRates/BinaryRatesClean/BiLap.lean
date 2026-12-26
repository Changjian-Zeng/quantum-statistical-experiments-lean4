import FlatReduction

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type}

theorem dz_nat_mul (i : D) (n : ℕ) (f : Poly D) :
    dz i ((n : Poly D) * f) = (n : Poly D) * dz i f := by
  rw [← map_natCast (C : ℂ →+* Poly D)]
  exact pderiv_C_mul

theorem db_nat_mul (i : D) (n : ℕ) (f : Poly D) :
    db i ((n : Poly D) * f) = (n : Poly D) * db i f := by
  rw [← map_natCast (C : ℂ →+* Poly D)]
  exact pderiv_C_mul

variable [Fintype D]

theorem bi_dz {l n : ℕ} {f : Poly D} (h : BiOrder (l+1) n f) (i : D) :
    BiOrder l n (dz i f) := by
  constructor
  · have e := dz_rz i f
    rw [h.1, dz_nat_mul, Nat.cast_succ, add_mul, one_mul, add_comm] at e
    exact (add_left_cancel e).symm
  · rw [← dz_rb, h.2, dz_nat_mul]

theorem bi_db {l n : ℕ} {f : Poly D} (h : BiOrder l (n+1) f) (i : D) :
    BiOrder l n (db i f) := by
  constructor
  · rw [← db_rz, h.1, db_nat_mul]
  · have e := db_rb i f
    rw [h.2, db_nat_mul, Nat.cast_succ, add_mul, one_mul, add_comm] at e
    exact (add_left_cancel e).symm

theorem flat_order {l n : ℕ} {f : Poly D} (h : BiOrder (l+1) (n+1) f) :
    BiOrder l n (flatLap f) := by
  have ord (i : D) := bi_dz (bi_db h i) i
  constructor
  · simp only [flatLap, rz, dz, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (ord i).1
  · simp only [flatLap, rb, db, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (ord i).2

theorem bi_charge {m n : ℕ} {f : Poly D} (h : BiOrder (n+m) n f) : Order m f := by
  rw [Order, charge, h.1, h.2, Nat.cast_add, add_mul, add_sub_cancel_left]

end SphereCalculus

#print axioms SphereCalculus.dz_nat_mul
#print axioms SphereCalculus.db_nat_mul
#print axioms SphereCalculus.bi_dz
#print axioms SphereCalculus.bi_db
#print axioms SphereCalculus.flat_order
#print axioms SphereCalculus.bi_charge
