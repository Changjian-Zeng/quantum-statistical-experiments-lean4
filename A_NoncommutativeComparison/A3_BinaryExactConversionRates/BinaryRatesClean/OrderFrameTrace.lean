import FormColumn

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

open Real
theorem mass_weighted {M : Sq I} {N : Sq O} {R : Matrix I O ℂ}
    (a : M.PosDef) (b : N.PosDef) {z m q : ℝ} (hm : 0 < m) (eq : z * q = log m)
    (h : M * R = Real.exp z • (R * N)) :
    massPower M q * R = m • (R * massPower N q) := by
  have e : R * (exp z • N) = M * R := by rw [Matrix.mul_smul, h]
  have t := mass_intertwine (b.smul (exp_pos z)).posSemidef a.posSemidef e q
  rw [← t,mass_rescale b.posSemidef q (exp_pos z).le,Matrix.mul_smul,
    rpow_def_of_pos (exp_pos _),log_exp,eq,exp_log hm]

theorem matrix_trace {m : J → ℝ} {R : J → Matrix I O ℂ} (p : ∀ j, 0 < m j)
    (l : ∑ j, (R j)ᴴ * R j = 1) (r : ∑ j, (m j)⁻¹ • (R j * (R j)ᴴ) = 1)
    {M : Sq I} {N : Sq O} (e : ∀ j, M * R j = m j • (R j * N)) :
    M.trace = N.trace := by
  calc
    _ = (M * ∑ j, (m j)⁻¹ • (R j * (R j)ᴴ)).trace := by rw [r, Matrix.mul_one]
    _ = ((∑ j, (R j)ᴴ * R j) * N).trace := by
      rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul,← Matrix.mul_assoc,e,Matrix.smul_mul,inv_smul_smul₀ (p j).ne',
        Matrix.trace_mul_comm,← Matrix.mul_assoc]
    _ = _ := by rw [l,Matrix.one_mul]

theorem column_reverse {n : ℕ} {R : J → Matrix (Fin n → I) O ℂ}
    (u : Charts Z) (v : Charts B) {m : J → ℝ}
    (r : ∑ j, (m j)⁻¹ • (R j * (R j)ᴴ) = 1)
    (h : ∀ j, rect u.H n * (rect u.H n)ᴴ * R j = R j * (v.H * v.Hᴴ)) :
    ∑ j, (m j)⁻¹ • (meetColumn u v (R j) * (meetColumn u v (R j))ᴴ) = 1 := by
  trans (rect u.H n)ᴴ * (∑ j, (m j)⁻¹ • (R j * (R j)ᴴ)) * rect u.H n
  · rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [meetColumn,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ v.Hᴴ,corner_left (rect_isometry u.hi n) (h j), Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [r,Matrix.mul_one,rect_isometry u.hi]

end ArcOrder
#print axioms ArcOrder.mass_weighted
#print axioms ArcOrder.matrix_trace
#print axioms ArcOrder.column_reverse
