import RowFamilies

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

theorem weighted_product {x : T → ℝ} (hx : present w x) (t : ℝ) :
    Real.exp (t * meanLog w x) = ∏ j, (x j) ^ (t * w.w j) := by
  rw [meanLog,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : w.w j = 0
  · simp [h]
  rw [Real.rpow_def_of_pos (hx j h)]
  congr 1
  ring

theorem masked_identity (m : Mask T) (X : Table T) :
    low m X = ∑ a ∈ Finset.univ.filter (seen m X), ∏ j, X.row j a ^ (m.w.w j) := by
  rw [low,Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold mass
  split
  next h => simpa [column] using weighted_product (mask_present h) 1
  rfl

theorem power_identity (h : admits i w X) (q : ℝ) :
    high i w q X = ∑ a ∈ Finset.univ.filter (fun b => 0 < X.row i b),
      X.row i a ^ (1+q) * ∏ j, X.row j a ^ (-q * w.w j) := by
  rw [high,Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  next ha =>
    have e : q * shift i w X a =
        Real.log (X.row i a) * q + -q * meanLog w (column X a) := by
      unfold shift
      ring
    rw [e,Real.exp_add,weighted_product (pivot h ha),Real.rpow_add ha,
      Real.rpow_one,Real.rpow_def_of_pos ha,mul_assoc]
    rfl
  next ha =>
    rw [le_antisymm (not_lt.mp ha) (X.nonneg i a),zero_mul]

def thermal (i : T) (w : Weights T) (X : Table T) (a : X.I) :=
  X.row i a * ∏ j, X.row j a ^ (-w.w j)

theorem thermal_identity (h : admits i w X) {a : X.I} (ha : 0 < X.row i a) :
    thermal i w X a = Real.exp (shift i w X a) := by
  rw [shift,sub_eq_add_neg,Real.exp_add,Real.exp_log ha,← neg_one_mul,
    weighted_product (pivot h ha)]
  simp [thermal,column]

theorem peak_identity (h : admits i w X) :
    IsGreatest (thermal i w X '' {a | 0 < X.row i a}) (Real.exp (peak i w X)) := by
  obtain ⟨a,ha,e⟩ := peak_spec i w X
  refine ⟨⟨a,ha,by rw [thermal_identity h ha,e]⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  rw [thermal_identity h hb,Real.exp_le_exp]
  exact shift_le w hb

def divergence (X : Table T) (i j : T) :=
  ∑ a, X.row i a * Real.log (X.row i a / X.row j a)

theorem derivative_identity (h : admits i w X) :
    drift i w X = ∑ j, w.w j * divergence X i j := by
  unfold drift divergence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j a => w.w j *
    (X.row i a * Real.log (X.row i a / X.row j a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (X.nonneg i a).eq_or_lt with e|ha
  · simp [← e]
  calc
    _ = ∑ j, w.w j * (X.row i a * (Real.log (X.row i a) - Real.log (X.row j a))) := by
      simp only [mul_sub,mul_left_comm (w.w _) (X.row i a),Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.sum_mul,w.norm,one_mul,shift,meanLog,column]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : w.w j = 0
      · simp [hj]
      rw [Real.log_div ha.ne' (h j hj a ha.ne')]

end RowSpectrum

#print axioms RowSpectrum.weighted_product
#print axioms RowSpectrum.masked_identity
#print axioms RowSpectrum.power_identity
#print axioms RowSpectrum.thermal
#print axioms RowSpectrum.thermal_identity
#print axioms RowSpectrum.peak_identity
#print axioms RowSpectrum.divergence
#print axioms RowSpectrum.derivative_identity
