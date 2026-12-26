import TangentRules

noncomputable section
namespace SphereCalculus
open MvPolynomial
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem db_rb (i : D) (f : Poly D) : db i (rb f) = db i f + rb (db i f) := by
  classical
  simp only [rb, db, map_sum, pderiv_mul, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · simp [pderiv_X, Pi.single_apply]
  · exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (db_db i j f)

theorem dz_rz (i : D) (f : Poly D) : dz i (rz f) = dz i f + rz (dz i f) := by
  classical
  simp only [rz, dz, map_sum, pderiv_mul, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · simp [pderiv_X, Pi.single_apply]
  · exact Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (pderiv_comm (Sum.inl i) (Sum.inl j) f)

theorem dz_rb (i : D) (f : Poly D) : dz i (rb f) = rb (dz i f) := by
  classical
  simp only [rb, dz, db, map_sum, pderiv_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_X_of_ne (by simp), zero_mul, zero_add, pderiv_comm (Sum.inl i) (Sum.inr j)]

theorem db_rz (i : D) (f : Poly D) : db i (rz f) = rz (db i f) := by
  classical
  simp only [rz, dz, db, map_sum, pderiv_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_X_of_ne (by simp), zero_mul, zero_add, pderiv_comm (Sum.inr i) (Sum.inl j)]

theorem rz_rb (f : Poly D) : rz (rb f) = rb (rz f) := by
  rw [rz]
  simp only [dz_rb]
  simp only [rb, db_rz]
  simp only [rz, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [dz_db, mul_left_comm]

theorem rb_sub (f g : Poly D) : rb (f - g) = rb f - rb g := by
  simp only [rb, db, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem rz_sub (f g : Poly D) : rz (f - g) = rz f - rz g := by
  simp only [rz, dz, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem tang_comm (i j : D) (f : Poly D) :
    tang i (tang j f) - tang j (tang i f) =
      X (Sum.inl i) * tang j f - X (Sum.inl j) * tang i f := by
  have e (k l : D) : db k (tang l f) =
      db k (db l f) - X (Sum.inl l) * (db k f + rb (db k f)) := by
    rw [← db_rb]
    simp [tang, db]
  have r (k : D) : rb (tang k f) = rb (db k f) - X (Sum.inl k) * rb (rb f) := by
    have z : rb (X (Sum.inl k)) = 0 := by simp [rb, db]
    rw [tang, rb_sub, rb_mul, z, zero_mul, zero_add]
  change db i (tang j f) - X (Sum.inl i) * rb (tang j f) -
    (db j (tang i f) - X (Sum.inl j) * rb (tang i f)) = _
  rw [e, e, r, r, db_db i j, tang, tang]
  ring

theorem tangL_comm [DecidableEq D] (i j : D) (f : Poly D) :
    tangL j (tang i f) - tang i (tangL j f) =
      ((if i = j then 1 else 0) - X (Sum.inl i) * X (Sum.inr j)) * charge f := by
  have xi : rz (X (Sum.inl i)) = X (Sum.inl i) := by
    simp [rz, dz, pderiv_X, Pi.single_apply]
  have xj : rb (X (Sum.inr j)) = X (Sum.inr j) := by
    simp [rb, db, pderiv_X, Pi.single_apply]
  have e : dz j (tang i f) = db i (dz j f) -
      ((if i = j then 1 else 0) * rb f + X (Sum.inl i) * rb (dz j f)) := by
    rw [← dz_db j i, ← dz_rb]
    simp [tang, dz, Pi.single_apply, add_comm]
  have d : db i (tangL j f) = db i (dz j f) -
      ((if i = j then 1 else 0) * rz f + X (Sum.inr j) * rz (db i f)) := by
    rw [← db_rz]
    simp [tangL, db, Pi.single_apply, eq_comm, add_comm]
  change dz j (tang i f) - X (Sum.inr j) * rz (tang i f) -
    (db i (tangL j f) - X (Sum.inl i) * rb (tangL j f)) = _
  rw [e, d, tang, tangL, rz_sub, rb_sub,
    rz_mul, rb_mul, xi, xj, rz_rb, charge]
  ring

end SphereCalculus

#print axioms SphereCalculus.db_rb
#print axioms SphereCalculus.dz_rz
#print axioms SphereCalculus.dz_rb
#print axioms SphereCalculus.db_rz
#print axioms SphereCalculus.rz_rb
#print axioms SphereCalculus.rb_sub
#print axioms SphereCalculus.rz_sub
#print axioms SphereCalculus.tang_comm
#print axioms SphereCalculus.tangL_comm
