import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QCert JointGrid CircleRead CircleLimits SphereCalculus MeasureTheory
open CongruentForms QuantumCommon ExteriorPowers
open scoped MatrixOrder ComplexOrder

theorem push_quad {D E : Type} [Fintype D] [Fintype E]
    (J : Matrix E D ℂ) (A : Sq D) (x : E → ℂ) :
    star x ⬝ᵥ (J * A * Jᴴ) *ᵥ x = star (Jᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Jᴴ *ᵥ x) := by
  rw [mulVec_mulVec, ← jdGram_pull, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {L : Type}

theorem push_form (W : Packet L) (l : L) (x : W.D → ℂ) :
    labelForm (invInput W) 0 l x = (star x ⬝ᵥ W.val l *ᵥ x).re := by
  change Real.exp 0 * inverseForm (W.val l)⁻¹ x = _
  rw [Real.exp_zero, one_mul, inverseForm, plus_inv_inv (W.hp _)]

variable [Fintype L] (k : PhaseLabel L) (X Y : Packet L) (J : Matrix Y.D X.D ℂ)
    (h : ∀ l, J * X.val l * Jᴴ ≤ Y.val l)

include h

theorem push_energy (P : Y.D → Polynomial ℂ) :
    labelEnergy (invInput X) 0 k.pick (polyMove Jᴴ P) ≤
      labelEnergy (invInput Y) 0 k.pick P := by
  apply integral_mono (label_int (invInput X) 0 k.pick k.meas (polyMove Jᴴ P))
    (label_int (invInput Y) 0 k.pick k.meas P)
  intro w
  have z := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp (h (k.pick w))).dotProduct_mulVec_nonneg
    (vecAt P (w ())))).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, push_quad] at z
  change labelForm (invInput X) 0 (k.pick w) (vecAt (polyMove Jᴴ P) (w ())) ≤
    labelForm (invInput Y) 0 (k.pick w) (vecAt P (w ()))
  refine (push_form X (k.pick w) (vecAt (polyMove Jᴴ P) (w ()))).trans_le ?_
  refine LE.le.trans_eq ?_ (push_form Y (k.pick w) (vecAt P (w ()))).symm
  rw [vec_move]
  exact sub_nonneg.mp z

theorem read_push : J * readOp k X * Jᴴ ≤ readOp k Y := by
  apply RegularBridge.read_le ((read_pos k X).posSemidef.mul_mul_conjTranspose_same J).1
    (read_pos k Y).1
  intro x
  rw [push_quad, ← flipped_value, ← flipped_value]
  apply (low_glb (reflect k) (invInput Y) x).2
  rintro _ ⟨P, rfl, rfl⟩
  refine le_trans ?_ (push_energy (reflect k) X Y J h P)
  exact (low_glb (reflect k) (invInput X) _).1
    ⟨polyMove Jᴴ P, vec_move Jᴴ P 0, rfl⟩

theorem partner_push : J * partner k X * Jᴴ ≤ partner k Y :=
  read_push (reflect k) X Y J h

theorem direct_push : J * directRead k X * Jᴴ ≤ directRead k Y := by
  rw [direct_eq, direct_eq]
  exact partner_push k X Y J h

end ArcOrder
#print axioms ArcOrder.push_quad
#print axioms ArcOrder.push_form
#print axioms ArcOrder.push_energy
#print axioms ArcOrder.read_push
#print axioms ArcOrder.partner_push
#print axioms ArcOrder.direct_push
