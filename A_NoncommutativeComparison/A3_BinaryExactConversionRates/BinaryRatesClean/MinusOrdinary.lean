import MinusOrder
import MinusInput
import MinusScalar
import ExpandRead
import PlusOrdinary
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 460000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

variable [Fintype L] [DecidableEq L] {b : L}

theorem minus_ordinary (hw : OpenPowers w) (r : Reading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i) :
    Ordinary (negCoeff b w (coeff w f)) (fun X => f (factors b X)) ∧
    Expanding (fun X => f (factors b X)) := by
  refine ⟨⟨?_,?_,?_,?_,?_,minus_value hw r b,?_,?_⟩,expand_read hw r hb hs⟩
  · intro i
    by_cases e : i = b
    · rw [negCoeff,ite_eq_left e]
      exact neg_nonneg.mpr (signed_slope hw r hb hp)
    rw [negCoeff,ite_eq_right e]
    exact div_nonneg (coeff_nonneg hw r _) (hs i e).le
  · rw [neg_degree]
    exact div_pos hp (neg_pos.mpr hb)
  · intro X h
    let _ : Nonempty (factors b X).D := h
    exact read_pos hw r _
  · intro X Y
    rw [factors_sum,r.add]
  · intro X Y
    rw [factors_prod,r.mul]
  · intro X Y U hu hv h
    exact unitary_read (X:=factors b X) (Y:=factors b Y) hw r U hu hv
      (form_intertwine b X Y U hu hv h)
  · intro E fe de X Y hx hy h
    exact minus_mono hw r hb hp hs hx hy h

omit [Fintype L] [DecidableEq L] in
theorem minus_input_recover (b : L) (X : Packet L) : minusInput b (factors b X) = X := by
  have e : minusAt b (formAt b X.val) = X.val := by
    funext i
    by_cases h : i = b
    · rw [h,minus_base,form_at_base,sq,CFC.sqrt_mul_sqrt_self _ (X.hp b).posSemidef.nonneg]
    rw [minus_other _ _ h,form_at_base,form_at_other _ _ h,sq,
      CFC.sqrt_mul_sqrt_self _ (form_sandwich_pos (X.hp b) (X.hp i)).posSemidef.nonneg,
      sandwich_back (form_sqrt_pos (X.hp b)) (X.hp i)]
  change packetOf (minusAt b (formAt b X.val)) _ = packetOf X.val X.hp
  unfold packetOf
  congr 1

end CongruentForms
#print axioms CongruentForms.minus_ordinary
#print axioms CongruentForms.minus_input_recover
