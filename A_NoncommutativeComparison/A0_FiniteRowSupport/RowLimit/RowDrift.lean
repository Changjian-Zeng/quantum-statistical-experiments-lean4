import RowMeans
import RowForms

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

def admits (i : T) (w : Weights T) (X : Table T) : Prop :=
  ∀ j, w.w j ≠ 0 → contains (X.row i) (X.row j)

def shift (i : T) (w : Weights T) (X : Table T) (a : X.I) :=
  Real.log (X.row i a) - meanLog w (column X a)

def drift (i : T) (w : Weights T) (X : Table T) := ∑ a, X.row i a * shift i w X a

variable {i : T} {w : Weights T} {X Y Z : Table T}

theorem admits_domain (h : admits i w X) (hy : Y ∈ domain X) : admits i w Y :=
  fun j hj => hy.1.2 i j (h j hj)

theorem pivot (h : admits i w X) {a : X.I} (ha : 0 < X.row i a) :
    present w (column X a) :=
  fun j hj => lt_of_le_of_ne (X.nonneg _ _) (h j hj a ha.ne').symm

theorem shift_pair (hx : admits i w X) (hy : admits i w Y) {a : X.I} {b : Y.I}
    (ha : 0 < X.row i a) (hb : 0 < Y.row i b) :
    shift i w (tensor X Y) (a,b) = shift i w X a + shift i w Y b := by
  unfold shift
  change Real.log (X.row i a * Y.row i b) - meanLog w (fun j =>
    column X a j * column Y b j) = _
  rw [Real.log_mul ha.ne' hb.ne',mean_product (pivot hx ha) (pivot hy hb)]
  ring

theorem shift_point (hx : admits i w X) (hy : admits i w Y) (a : X.I) {b : Y.I}
    (hb : 0 < Y.row i b) :
    X.row i a * (1 + (shift i w Y b - shift i w X a)) ≤
      Y.row i b * ratio w (column X a) (column Y b) := by
  rcases (X.nonneg i a).eq_or_lt with e|ha
  · rw [← e,zero_mul]
    exact mul_nonneg hb.le (ratio_pos _ (fun _ => X.nonneg _ _) (fun _ => Y.nonneg _ _))
  apply le_trans (mul_le_mul_of_nonneg_left
    (show 1 + (shift i w Y b - shift i w X a) ≤ Real.exp (shift i w Y b - shift i w X a)
      by rw [add_comm]; exact Real.add_one_le_exp _) ha.le)
  have eq : shift i w Y b - shift i w X a =
      (Real.log (Y.row i b) - Real.log (X.row i a)) +
        (meanLog w (column X a) - meanLog w (column Y b)) := by unfold shift; ring
  rw [eq,Real.exp_add,Real.exp_sub,Real.exp_log hb,Real.exp_log ha,← mul_assoc,
    mul_div_cancel₀ _ ha.ne']
  exact mul_le_mul_of_nonneg_left (mean_ratio (pivot hx ha) (pivot hy hb)) hb.le

omit [Fintype T] in
theorem kernel_zero {K : Y.I → X.I → ℝ} (p : ∀ b a, 0 ≤ K b a)
    (r : ∀ t b, ∑ a, K b a * X.row t a = Y.row t b) {b : Y.I} (hb : Y.row i b = 0)
    (a : X.I) : K b a * X.row i a = 0 :=
  le_antisymm ((Finset.single_le_sum (f := fun c => K b c * X.row i c)
    (fun _ _ => mul_nonneg (p _ _) (X.nonneg _ _)) (Finset.mem_univ a)).trans_eq
      ((r i b).trans hb)) (mul_nonneg (p _ _) (X.nonneg _ _))

theorem shift_sum (hx : admits i w X) (hy : admits i w Y)
    {K : Y.I → X.I → ℝ} (p : ∀ b a, 0 ≤ K b a)
    (r : ∀ t b, ∑ a, K b a * X.row t a = Y.row t b) (b : Y.I) :
    Y.row i b * shift i w Y b ≤ ∑ a, K b a * (X.row i a * shift i w X a) := by
  rcases (Y.nonneg i b).eq_or_lt with e|hb
  · simp only [← mul_assoc,kernel_zero (X := X) (Y := Y) p r e.symm,← e,zero_mul,
      Finset.sum_const_zero,le_refl]
  have l : ∑ a, (K b a * X.row i a * (1 + shift i w Y b) -
      K b a * (X.row i a * shift i w X a)) ≤
      ∑ a, K b a * ratio w (column X a) (column Y b) * Y.row i b := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h := mul_le_mul_of_nonneg_left (shift_point hx hy a hb) (p b a)
    linarith
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,r,← Finset.sum_mul,
    ratio_sum w X Y K r b (pivot hy hb)] at l
  linarith

end RowSpectrum

#print axioms RowSpectrum.admits
#print axioms RowSpectrum.shift
#print axioms RowSpectrum.drift
#print axioms RowSpectrum.admits_domain
#print axioms RowSpectrum.pivot
#print axioms RowSpectrum.shift_pair
#print axioms RowSpectrum.shift_point
#print axioms RowSpectrum.kernel_zero
#print axioms RowSpectrum.shift_sum
