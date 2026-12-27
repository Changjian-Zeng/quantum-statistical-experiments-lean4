import NcFloorRelative
import NcLiftBound
import NcDimBound

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

scoped notation "FloorRate" => (fun (D : Type) [Fintype D] (γ : ℝ) =>
  DimCd (Fintype.card D) / FloorMu D γ)

theorem floor_dim_cap (d : ℕ) :
    ((d:ℝ) * d)^2 * 5 ≤ DimCd d := by
  have hw : (d:ℝ)^4 ≤ ((d:ℝ) + 1)^8 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 4).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide))
  dsimp only
  nlinarith [show 0 ≤ ((d:ℝ)+1)^8 by positivity]

variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
  {γ : ℝ} {C W : Sq ((U ⊕ Q) × (U ⊕ Q))}

theorem floor_local_factor (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    [Nonempty U] (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    ∃ C W, FloorFactor (FloorK U Q) (choiOnPairs (FloorMap U Q γ)) (FloorMu (U ⊕ Q) γ) C W := by
  obtain ⟨hp,ho⟩ := floor_order U Q hg hg'
  exact floor_factor (floor_k_adj U Q) (floor_k_idem U Q) (floor_k_choi U Q γ)
    (floor_choi_k U Q γ) hp ho

theorem floor_lift_bound (Q : Type) [Fintype Q] [DecidableEq Q]
    (h : U) (a b : U × U) :
    ‖SlotChoi (LiftSlot Q h (single a b 1))‖ ≤ DimCd (Fintype.card (U ⊕ Q)) := by
  apply (floor_entry_norm _ (r := 5) _).trans
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact floor_dim_cap _
  exact fun x y => lift_slot_bound Q h a b (x.2,y.2) (x.1,y.1)

omit [Fintype U] [Fintype Q] in
theorem floor_slot_id :
    SlotChoi (1 : Sq ((U ⊕ Q) × (U ⊕ Q))) =
      vecProj (FloorVec (1 : Sq (U ⊕ Q))) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.one_apply,vecProj_apply,eq_comm,ite_and]
  split_ifs <;> rfl

theorem FloorFactor.letter
    (f : FloorFactor (FloorK U Q) (choiOnPairs (FloorMap U Q γ)) (FloorMu (U ⊕ Q) γ) C W)
    (h : U) (hg : 0 < γ) (hg' : γ ≤ 1/2) (a : Letter U) :
    ‖W * SlotChoi (LiftSlot Q h (LetterMat a)) * Wᴴ‖ ≤
      (1-γ)⁻¹ * LetterWeight (FloorRate (U ⊕ Q) γ) a := by
  have hp : 0 < 1-γ := by linarith
  rcases a with u | ⟨a,b⟩
  · change ‖W * SlotChoi (LiftSlot Q h 1) * Wᴴ‖ ≤ (1-γ)⁻¹ * 1
    rw [lift_slot_one,mul_one,floor_slot_id]
    apply f.dom (vecProj_posSemidef _) hp
    rw [floor_choi]
    exact le_add_of_nonneg_right
      ((floor_h_psd U Q).smul (div_nonneg hg.le (Nat.cast_nonneg _))).nonneg
  change ‖W * SlotChoi (LiftSlot Q h (single a b 1)) * Wᴴ‖ ≤ (1-γ)⁻¹ * FloorRate (U ⊕ Q) γ
  apply (f.norm _).trans
  have hm := f.pos
  apply (mul_le_mul_of_nonneg_left (floor_lift_bound Q h a b) (inv_pos.mpr hm).le).trans
  rw [← div_eq_inv_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_inv₀ hp |>.mpr (by linarith))

end NoncommutingTargetRates
