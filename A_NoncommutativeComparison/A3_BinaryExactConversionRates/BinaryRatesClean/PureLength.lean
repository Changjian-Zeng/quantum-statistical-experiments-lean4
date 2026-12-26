import TypeMaximum

noncomputable section
namespace RayForms
open CongruentForms Matrix
set_option maxHeartbeats 500000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] {n : ℕ}

theorem pure_length_pow (x : D → ℂ) (n : ℕ) :
    (∑ t, ‖pureCoord n x t‖^2) = (∑ i, ‖x i‖^2)^n := by
  let b (i : D) := ‖x i‖^2
  let a (w : Fin n → D) := ∏ i, b (w i)
  have e := type_fiber a (fun w v h => by simp only [a,word_prod,h])
  have e' := e.trans (Fintype.sum_pow b n).symm
  simp only [pure_coord_sq]
  simpa only [a,word_prod,repr_type,nsmul_eq_mul] using e'

theorem pure_length (x : D → ℂ) (hx : (∑ i, ‖x i‖^2) = 1) (n : ℕ) :
    (∑ t, ‖pureCoord n x t‖^2) = 1 := by
  rw [pure_length_pow,hx,one_pow]

theorem continuous_pure (n : ℕ) : Continuous (pureCoord (D:=D) n) := by
  refine continuous_pi fun t => ?_
  unfold pureCoord
  exact continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _)

theorem continuous_test (U : Matrix E (↥(typeSet D n)) ℂ) :
    Continuous (fun x : D → ℂ => ∑ i, ‖(U *ᵥ pureCoord n x) i‖^2) := by
  refine continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.norm ?_) _
  simp only [Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun t _ =>
    continuous_const.mul ((continuous_apply t).comp (continuous_pure n))

end RayForms
#print axioms RayForms.pure_length_pow
#print axioms RayForms.pure_length
#print axioms RayForms.continuous_pure
#print axioms RayForms.continuous_test
