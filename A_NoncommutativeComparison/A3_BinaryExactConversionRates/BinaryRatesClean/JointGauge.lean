import BlockSupply

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

def gauge (s : ℝ) (H : Sq I) : ℝ :=
  (massPower H ((1-s)⁻¹)).trace.re ^ ((1:ℝ)/((1-s)⁻¹))

theorem mass_eval {A : D → Sq I} {a : D → ℝ}
    (pa : ProjectionFamily A) (ha : ∀ i, 0 ≤ a i) (p : ℝ) :
    massPower (binEval A a) p = binEval A (fun i => a i ^ p) := by
  classical
  have hp : (binEval A a).PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    (atAngle_proj_pos (pa.herm i) (pa.idem i)).smul (ha i)
  rw [massPower,dite_eq_left hp]
  let R := (unit_spectrum hp).choose
  let v := (unit_spectrum hp).choose_spec.choose
  obtain ⟨r,_,_,e⟩ := (unit_spectrum hp).choose_spec.choose_spec
  have inter : (1:Sq I) * binEval R v = binEval A a * 1 := by
    rw [Matrix.one_mul,Matrix.mul_one]
    exact e
  simpa only [Matrix.one_mul,Matrix.mul_one] using
    eval_intertwine pa r inter (fun u => u ^ p)

theorem gauge_eval {A : I → Sq I} {a : I → ℝ}
    (pa : ProjectionFamily A) (ta : ∀ i, (A i).trace.re = 1) (ha : ∀ i, 0 ≤ a i) (s : ℝ) :
    gauge s (binEval A a) = momentSize a s := by
  rw [gauge,mass_eval pa ha,eval_unit_trace ta,momentSize]

theorem gauge_nonneg {H : Sq I} (hp : H.PosSemidef) (s : ℝ) : 0 ≤ gauge s H := by
  obtain ⟨A,a,pa,ta,ha,eq⟩ := unit_spectrum hp
  rw [← eq,gauge_eval pa ta ha,momentSize]
  exact rpow_nonneg (Finset.sum_nonneg fun i _ => rpow_nonneg (ha i) _) _

end JointGrid
#print axioms JointGrid.gauge
#print axioms JointGrid.mass_eval
#print axioms JointGrid.gauge_eval
#print axioms JointGrid.gauge_nonneg
