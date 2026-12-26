import RealFamily

noncomputable section
namespace CircleRead
open CircleLimits Matrix MeasureTheory SphereCalculus SphereMoments JointGrid CongruentForms ExteriorPowers QCert
open scoped MatrixOrder ComplexOrder

variable {L : Type}

def directLow (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) : ℝ :=
  sInf {a | ∃ P : W.D → Polynomial ℂ, vecAt P 0 = x ∧
    (∫ w, (star (vecAt P (w ())) ⬝ᵥ W.val (k.pick w) *ᵥ vecAt P (w ())).re
      ∂directions Unit) = a}

variable [Fintype L]

theorem reverse_value (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) :
    (star x ⬝ᵥ readOp k W *ᵥ x).re = directLow (reflect k) W x := by
  refine (flipped_value k W x).symm.trans ?_
  have eq (P : W.D → Polynomial ℂ) :
      labelEnergy (invInput W) 0 (reflect k).pick P =
      ∫ w, (star (vecAt P (w ())) ⬝ᵥ W.val ((reflect k).pick w) *ᵥ vecAt P (w ())).re
        ∂directions Unit := by
    unfold labelEnergy
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change Real.exp 0 * inverseForm (W.val ((reflect k).pick w))⁻¹ (vecAt P (w ())) = _
    rw [Real.exp_zero, one_mul, inverseForm, plus_inv_inv (W.hp _)]
  unfold directLow
  change sInf {a | ∃ P : W.D → Polynomial ℂ, vecAt P 0 = x ∧
    labelEnergy (invInput W) 0 (reflect k).pick P = a} = _
  simp_rw [eq]

theorem direct_value (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) :
    (star x ⬝ᵥ partner k W *ᵥ x).re = directLow k W x := by
  simpa only [partner,reflect_reflect] using reverse_value (reflect k) W x

theorem direct_unique (k : PhaseLabel L) (W : Packet L) {A : Sq W.D} (a : A.PosDef)
    (e : ∀ x, (star x ⬝ᵥ A *ᵥ x).re = directLow k W x) : A = partner k W :=
  quad_unique a (read_pos (reflect k) W) (fun x => (e x).trans (direct_value k W x).symm)

end CircleRead
#print axioms CircleRead.directLow
#print axioms CircleRead.reverse_value
#print axioms CircleRead.direct_value
#print axioms CircleRead.direct_unique
