import AlgebraRead
import JointSpectrum

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

def massPower (T : Sq I) (s : ℝ) : Sq I := by
  classical
  exact if h : T.PosSemidef then
    binEval (unit_spectrum h).choose (fun i => (unit_spectrum h).choose_spec.choose i ^ s)
  else 0

theorem mass_power {A : D → Sq I} {m : D → ℝ}
    (pa : ProjectionFamily A) (hm : ∀ i, 0 < m i) (s : ℝ) :
    massPower (binEval A m) s = binEval A (fun i => m i ^ s) := by
  classical
  have hp : (binEval A m).PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    (atAngle_proj_pos (pa.herm i) (pa.idem i)).smul (hm i).le
  rw [massPower,dite_eq_left hp]
  let R := (unit_spectrum hp).choose
  let v := (unit_spectrum hp).choose_spec.choose
  obtain ⟨r,_,_,e⟩ := (unit_spectrum hp).choose_spec.choose_spec
  have inter : (1:Sq I) * binEval R v = binEval A m * 1 := by
    rw [Matrix.one_mul,Matrix.mul_one]
    exact e
  simpa only [Matrix.one_mul,Matrix.mul_one] using
    eval_intertwine pa r inter (fun u => u ^ s)

theorem mass_spectrum {M : Sq I} (hp : M.PosDef) :
    ∃ (A : I → Sq I) (m : I → ℝ), ProjectionFamily A ∧
      (∀ i, 0 < m i) ∧ binEval A m = M := by
  obtain ⟨A,m,_,pa,_,hm,_,e,_⟩ := joint_spectrum hp hp.posSemidef rfl
  exact ⟨A,m,pa,hm,e⟩

end RegularBridge
#print axioms RegularBridge.massPower
#print axioms RegularBridge.mass_power
#print axioms RegularBridge.mass_spectrum
