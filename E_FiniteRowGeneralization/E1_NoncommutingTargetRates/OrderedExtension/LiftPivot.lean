import LiftReal

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

def marker (i : T) : System T :=
  state (ray (fun j => if j = i then 1 else 2)
    (fun j => by split <;> norm_num))

theorem total_marker (i j : T) :
    totalMass (marker i) j = if j = i then 1 else 2 := by
  unfold marker
  rw [total_ray]

def peak (i : T) : System T :=
  state (ray (fun j => if j = i then 2 else 1)
    (fun j => by split <;> norm_num))

theorem total_peak (i j : T) :
    totalMass (peak i) j = if j = i then 2 else 1 := by
  unfold peak
  rw [total_ray]

variable [Fintype T] {s : Scale X} (hd : s.d = 0)
include hd

theorem peak_exists : ∃ i : T, H s (peak i) ≠ 1 := by
  by_contra! bad
  have build (S : Finset T) :
      ∃ A : System T, H s A = 1 ∧ (∀ i, 1 ≤ totalMass A i) ∧ ∀ i ∈ S, 1 < totalMass A i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,H_one s,by simp [total_one],by simp⟩
    | @insert i S _ ih =>
      obtain ⟨A,ha,u,v⟩ := ih
      have le (j : T) : 1 ≤ totalMass (peak i) j := by rw [total_peak]; split <;> norm_num
      refine ⟨A*peak i,by rw [H_prod,ha,bad,mul_one],?_,?_⟩
      · intro j
        rw [total_prod,Pi.mul_apply]
        exact one_le_mul_of_one_le_of_one_le (u j) (le j)
      intro j hj
      rw [total_prod,Pi.mul_apply]
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [total_peak,ite_eq_left rfl]
        linarith [u j]
      exact (v j h).trans_le (le_mul_of_one_le_right (total_pos _ _).le (le j))
  obtain ⟨A,h,_,u⟩ := build Finset.univ
  let B := state (ray (fun i => totalMass A i - 1)
    (fun i => sub_pos.mpr (u i (Finset.mem_univ _))))
  have m : totalMass A = totalMass (B+1) := by
    rw [total_sum,total_one]
    unfold B
    rw [total_ray]
    funext i
    simp
  have e := H_balanced hd m
  rw [H_sum,H_one,h] at e
  linarith [H_pos s B]

theorem pivot : ∃ i : T, ∀ A, H s A = totalMass A i := by
  obtain ⟨i,h⟩ := peak_exists hd
  refine ⟨i,fun A => ?_⟩
  let C := state (weight T (totalMass A i) (total_pos A i))
  have e : totalMass (A*peak i + C) = totalMass (A + C*peak i) := by
    rw [total_sum,total_sum,total_prod,total_prod]
    unfold C
    rw [total_weight]
    funext j
    simp only [Pi.add_apply,Pi.mul_apply,total_peak]
    split
    next e => rw [e]; ring
    ring
  have a := H_balanced hd e
  have c : H s C = totalMass A i := H_scalar s (total_pos _ _)
  rw [H_sum,H_sum,H_prod,H_prod,c] at a
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linarith

end PacketSystems.Lift
