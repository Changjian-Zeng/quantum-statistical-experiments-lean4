import QuantumDivergenceIdentification.Evaluation
import QuantumDivergenceIdentification.ReadingLaws
import QuantumDivergenceIdentification.SectorTables

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000

def chart (x : Rows) := Classical.choice (charts_exist x.val)
def framed (x : Rows) := frame x.state (chart x)
def flipped (x : Rows) : Rows where
  D := x.D
  val := swapPair x.val
  state := swap_state x.state

theorem flipped_meet (x : Rows) (h : HasMeet x.val) : HasMeet (flipped x).val := by
  obtain ⟨w,n,h,k⟩ := h
  exact ⟨w,n,k,h⟩

theorem blank_form (i : Fin 2) (t : ℝ) : (framed Rows.blank).val i t = 1 := by
  change (chart Rows.blank).form i t = 1
  have h : atAnglePower (Rows.blank.val i) (-2*t) = 1 := by
    rw [← (PinRev.mass_angle (A := Rows.blank.val i) Matrix.PosDef.one t).1]
    change massPower (1 : Sq Unit) (-t) = 1
    simpa using (PinRev.mass_exp (D := Unit) 0 t)
  rw [Charts.form_restore _ Rows.blank.state,h,Matrix.mul_one,Charts.hi]

theorem normalized (a : Operator) (q : ℝ) : evaluate a q (framed Rows.blank) = 1 := by
  let b := framed Rows.blank
  have n : Nonempty b.D := (chart Rows.blank).nonempty
    (ArcRates.meet_of_sub_rev Rows.blank.state le_rfl)
  have h : Fintype.card b.D ≤ 1 := (chart Rows.blank).size.trans (by change Fintype.card Unit ≤ 1; simp)
  let _ : Subsingleton b.D := ⟨Fintype.card_le_one_iff.mp h⟩
  let _ : Inhabited b.D := Classical.inhabited_of_nonempty n
  let _ : Unique b.D := uniqueOfSubsingleton default
  let U : Matrix (b.D × b.D) b.D ℂ := Matrix.of fun _ _ => 1
  have e : Iso (b.prod b) b := by
    refine ⟨U,?_,?_,fun i t => ?_⟩
    · change Uᴴ * U = 1
      ext i j : 1
      simp [Matrix.mul_apply,U,Matrix.one_apply,Subsingleton.elim i j]
    · change U * Uᴴ = 1
      ext i j : 1
      simp [Matrix.mul_apply,U,Matrix.one_apply,Subsingleton.elim i j]
    · change (b.val i t ⊗ₖ b.val i t) * U = U * b.val i t
      rw [show b.val i t = 1 from blank_form i t,one_kronecker_one,Matrix.one_mul,Matrix.mul_one]
  have r := eval_iso a q e
  rw [eval_prod] at r
  exact mul_left_cancel₀ (eval_pos a q b).ne' (r.trans (mul_one _).symm)

end QuantumDivergenceIdentification
