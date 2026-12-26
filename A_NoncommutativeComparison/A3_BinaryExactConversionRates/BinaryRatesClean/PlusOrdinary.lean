import PlusRead
import FormUnitary
import UnitaryRead

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge SingleSign
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 400000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

theorem plus_sum (X Y : Packet L) :
    plusFactors (X.sum Y) = (plusFactors X).sum (plusFactors Y) := by
  unfold plusFactors Packet.sum
  congr 1
  funext i
  change CFC.sqrt ((blk (X.val i) (Y.val i))⁻¹) =
    blk (CFC.sqrt ((X.val i)⁻¹)) (CFC.sqrt ((Y.val i)⁻¹))
  rw [form_inv_sum (X.hp i) (Y.hp i),form_sqrt_sum (X.hp i).inv (Y.hp i).inv]

theorem plus_prod (X Y : Packet L) :
    plusFactors (X.prod Y) = (plusFactors X).prod (plusFactors Y) := by
  unfold plusFactors Packet.prod
  congr 1
  funext i
  change CFC.sqrt ((X.val i ⊗ₖ Y.val i)⁻¹) =
    CFC.sqrt ((X.val i)⁻¹) ⊗ₖ CFC.sqrt ((Y.val i)⁻¹)
  rw [form_inv_prod (X.hp i) (Y.hp i),form_sqrt_prod (X.hp i).inv (Y.hp i).inv]

theorem plus_intertwine (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) :
    ∀ i, U * CFC.sqrt ((X.val i)⁻¹) = CFC.sqrt ((Y.val i)⁻¹) * U :=
  fun i => form_sqrt_unitary (X.hp i).inv (Y.hp i).inv hu hv
    (form_inv_unitary (X.hp i) (Y.hp i) (h i))

theorem plus_ordinary [Fintype L] [DecidableEq L] (hw : OpenPowers w)
    (r : Reading w f) (hs : ∀ i, 0 < w i) :
    Ordinary (posCoeff w (coeff w f)) (fun X => f (plusFactors X)) := by
  have p := coeff_nonneg hw r
  have deg := (normalized_positive hw p (fun i h => ((hs i).not_ge h.le).elim)
    (coeff_sum hw r)).1
  refine ⟨fun i => div_nonneg (p i) (hs i).le,zero_lt_one.trans_le deg,
    ?_,?_,?_,plus_scalar hw r,?_,?_⟩
  · intro X h
    let _ : Nonempty (plusFactors X).D := h
    exact read_pos hw r _
  · intro X Y
    rw [plus_sum,r.add]
  · intro X Y
    rw [plus_prod,r.mul]
  · intro X Y U hu hv h
    exact unitary_read (X := plusFactors X) (Y := plusFactors Y) hw r U hu hv (plus_intertwine X Y U hu hv h)
  · intro E fe de X Y hx hy h
    exact plus_mono hw r hs hx hy h

end CongruentForms
#print axioms CongruentForms.plus_sum
#print axioms CongruentForms.plus_prod
#print axioms CongruentForms.plus_intertwine
#print axioms CongruentForms.plus_ordinary
