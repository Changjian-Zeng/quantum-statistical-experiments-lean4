import DegreeLaws
import ScaleLaw

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L : Type} {g : Packet L → ℝ} {c s t : L → ℝ}

def stretchBy (s : L → ℝ) (hs : ∀ i, 0 < s i) (P : Packet L) : Packet L :=
  packetOf (fun i => s i • P.val i) (fun i => (P.hp i).smul (hs i))

variable [Fintype L]

def weightFactor (c s : L → ℝ) : ℝ := ∏ i, s i ^ degreePart c i

theorem weight_pos (c : L → ℝ) (hs : ∀ i, 0 < s i) : 0 < weightFactor c s :=
  Finset.prod_pos fun i _ => rpow_pos_of_pos (hs i) _

theorem weight_exp (c : L → ℝ) (hs : ∀ i, 0 < s i) :
    weightFactor c s = exp (∑ i, log (s i) * degreePart c i) := by
  rw [weightFactor,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => rpow_def_of_pos (hs i) _

theorem weight_degree (hd : 0 < ∑ i, c i) (hs : ∀ i, 0 < s i) :
    weightFactor c s ^ (∑ i, c i) = exp (∑ i, log (s i) * c i) := by
  rw [rpow_def_of_pos (weight_pos c hs),weight_exp c hs,log_exp,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [degreePart,mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem weight_mul (c : L → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) :
    weightFactor c (fun i => s i * t i) = weightFactor c s * weightFactor c t := by
  unfold weightFactor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_rpow (hs i).le (ht i).le

theorem weight_const (hd : 0 < ∑ i, c i) {a : ℝ} (ha : 0 < a) :
    weightFactor c (fun _ => a) = a := by
  have sum : ∑ i, degreePart c i = 1 := by
    simp only [degreePart,← Finset.sum_div,div_self hd.ne']
  rw [weight_exp c (fun _ => ha),← Finset.mul_sum,sum,mul_one,exp_log ha]

theorem weight_scale (hd : 0 < ∑ i, c i) {a : ℝ} (ha : 0 < a) (hs : ∀ i, 0 < s i) :
    weightFactor c (fun i => a * s i) = a * weightFactor c s := by
  rw [weight_mul c (fun _ => ha) hs,weight_const hd ha]

theorem weight_pow (c : L → ℝ) (hs : ∀ i, 0 < s i) (n : ℕ) :
    weightFactor c (fun i => s i ^ n) = weightFactor c s ^ n := by
  rw [weight_exp c (fun i => pow_pos (hs i) n),weight_exp c hs,← exp_nat_mul,Finset.mul_sum]
  simp only [log_pow,mul_assoc]

theorem stretch_value (h : Ordinary c g) (s : L → ℝ) (hs : ∀ i, 0 < s i) (P : Packet L) :
    g (stretchBy s hs P) = weightFactor c s ^ (∑ i, c i) * g P := by
  rw [weight_degree h.degree hs]
  have e := scale_ordinary h (fun i => log (s i)) P
  unfold formScale at e
  simpa only [stretchBy,exp_log (hs _)] using e

end CongruentForms
#print axioms CongruentForms.stretchBy
#print axioms CongruentForms.weightFactor
#print axioms CongruentForms.weight_pos
#print axioms CongruentForms.weight_exp
#print axioms CongruentForms.weight_degree
#print axioms CongruentForms.weight_mul
#print axioms CongruentForms.weight_const
#print axioms CongruentForms.weight_scale
#print axioms CongruentForms.weight_pow
#print axioms CongruentForms.stretch_value
