import BinaryPinScalar

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

variable (χ : Space →+* ℝ) (h : ∀ x, 0 ≤ χ x)
include h

theorem char_diag (a : ℝ) (ha : 0 < a) : χ (label a a ha ha) = a := by
  let r : ℝ≥0 := ⟨a,ha.le⟩
  have hr : 0 < r := ha
  rw [show label a a ha ha = r • (1:Space) from label_diag hr,scalar_real χ h]
  rfl

theorem char_prod (t : ℝ) : χ (axis t) * χ (other t) = exp t := by
  rw [← map_mul,axis_pair,char_diag χ h]

theorem char_pos (t : ℝ) : 0 < χ (axis t) :=
  lt_of_le_of_ne (h _) (fun e => by
    have w := char_prod χ h t
    rw [← e,zero_mul] at w
    exact (exp_pos t).ne w)

def char_axis (χ : Space →+* ℝ) (h : ∀ x, 0 ≤ χ x) : ℝ →+ ℝ where
  toFun t := log (χ (axis t))
  map_zero' := by rw [axis_zero,map_one,log_one]
  map_add' s t := by rw [axis_add,map_mul,log_mul (char_pos χ h s).ne' (char_pos χ h t).ne']

theorem char_left (t : ℝ) : exp (char_axis χ h t) = χ (axis t) :=
  exp_log (char_pos χ h t)

theorem char_formula (d : ℝ) (eq : ∀ t, char_axis χ h t = d*t)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    χ (label a b ha hb) = a^d * b^(1-d) := by
  have p (t : ℝ) : χ (axis t) = exp (d*t) := by rw [← char_left χ h,eq]
  have q (t : ℝ) : χ (other t) = exp ((1-d)*t) := by
    apply mul_left_cancel₀ (char_pos χ h t).ne'
    rw [char_prod χ h,p,← exp_add]
    congr 1
    ring
  rw [label_axes a b ha hb,map_mul,p,q,rpow_def_of_pos ha,rpow_def_of_pos hb,
    mul_comm d,mul_comm (1-d)]

theorem char_gap (mono : ∀ {x y}, Rel x y → χ y ≤ χ x) (t : ℝ) (_ht : 0 < t) :
    char_axis χ h t ≤ 0 ∨ t ≤ char_axis χ h t := by
  have m := mono (axis_merge t)
  rw [char_diag χ h,map_add] at m
  apply (or_congr exp_le_exp exp_le_exp).mp
  rw [exp_zero,char_left]
  by_contra! u
  nlinarith only [char_prod χ h t,mul_le_mul_of_nonneg_left m (h (axis t)),
    mul_pos (sub_pos.mpr u.1) (sub_pos.mpr u.2)]

theorem char_mid (mono : ∀ {x y}, Rel x y → χ x ≤ χ y) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ char_axis χ h t ∧ char_axis χ h t ≤ t := by
  have m := mono (axis_merge t)
  rw [char_diag χ h,map_add] at m
  have e := one_le_exp_iff.mpr ht
  apply (and_congr exp_le_exp exp_le_exp).mp
  rw [exp_zero,char_left]
  constructor
  · by_contra! q
    nlinarith only [char_prod χ h t,mul_le_mul_of_nonneg_left m (h (axis t)),
      mul_pos (sub_pos.mpr q) (sub_pos.mpr (q.trans_le e))]
  · by_contra! q
    nlinarith only [char_prod χ h t,mul_le_mul_of_nonneg_left m (h (axis t)),
      mul_pos (sub_pos.mpr q) (sub_pos.mpr (e.trans_lt q))]

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.char_diag
#print axioms PinnedRates.Faithful.char_prod
#print axioms PinnedRates.Faithful.char_pos
#print axioms PinnedRates.Faithful.char_axis
#print axioms PinnedRates.Faithful.char_left
#print axioms PinnedRates.Faithful.char_formula
#print axioms PinnedRates.Faithful.char_gap
#print axioms PinnedRates.Faithful.char_mid
