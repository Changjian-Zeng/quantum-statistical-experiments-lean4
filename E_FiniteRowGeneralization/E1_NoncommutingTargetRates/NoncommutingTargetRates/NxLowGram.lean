import NxLowPick

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q

theorem low_disjoint {S t : Sx} (h : Disjoint S t) (A : S → Sq D) (B : Sq (t → D)) :
    slotEmbed t B * SlotTensor (OnSet S A) = SlotTensor (OnSet S A) * slotEmbed t B := by
  have he (x y : t → D) :
      slotEmbed t (single x y (1:ℂ)) * SlotTensor (OnSet S A) =
        SlotTensor (OnSet S A) * slotEmbed t (single x y (1:ℂ)) := by
    rw [← low_tensor_single,← low_product,slot_tensor_mul,slot_tensor_mul]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · have ht := disjoint_left.mp h hj
      simp only [dite_eq_right ht,Matrix.one_mul,Matrix.mul_one]
    simp only [dite_eq_right hj,Matrix.one_mul,Matrix.mul_one]
  rw [← unit_expansion B,slotEmbed_sum,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun z _ => by rw [slotEmbed_smul,Matrix.smul_mul,Matrix.mul_smul,he]

theorem low_pick_gram (u : U) (S : Sx) :
    ∑ z : S → Q, (LowPick u S z)ᴴ * LowPick u S z = OccupQ P S := by
  simp only [low_pick_slot,← slotEmbed_star,← slotEmbed_mul,conjTranspose_single,star_one,
    single_mul_single_same,mul_one]
  rw [← slotEmbed_sum,low_diag_tensor,← low_product]
  have h (j : Fin m) : OnSet S (fun _ => 1 - P) j = if j ∈ S then 1-P else 1 := by
    by_cases hj : j ∈ S <;> simp [hj]
  rw [funext h]

end NoncommutingTargetRates
