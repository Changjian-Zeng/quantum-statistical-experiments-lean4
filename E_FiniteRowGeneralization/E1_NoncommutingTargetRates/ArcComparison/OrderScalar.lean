import OrderDrift
import PinRevOrdinary

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 850000

variable {L : Type} [DecidableEq L] {b : L} {D : Packet L → ℝ}

def relative (b : L) (x : L → ℝ) (i : L) : ℝ := if i = b then 0 else x i

theorem relative_base (b : L) (x : L → ℝ) : relative b x b = 0 := by simp [relative]

def Tangent.axis (r : Tangent b D) : (L → ℝ) →+ ℝ where
  toFun x := -D (scalarInput (relative b x))
  map_zero' := by
    rw [show relative b 0 = (fun _ => 0) by funext i; simp [relative],r.common,neg_zero]
  map_add' x y := by
    have k : relative b (x+y) = relative b x + relative b y := by
      funext i
      by_cases h : i = b <;> simp [relative,h]
    rw [k,r.plus,relative_base,relative_base,exp_zero,one_mul,one_mul,add_comm,neg_add]

theorem Tangent.axis_mono (r : Tangent b D) : Monotone r.axis := by
  intro x y h
  rw [← sub_nonneg,← map_sub]
  change 0 ≤ -D (scalarInput (relative b (y-x)))
  apply neg_nonneg.mpr
  apply r.sign _ (relative_base b _)
  intro i
  by_cases hi : i = b
  · rw [hi,relative_base]
  rw [relative,ite_eq_right hi,Pi.sub_apply]
  exact sub_nonneg.mpr (h i)

variable [Fintype L]

theorem Tangent.scalar (r : Tangent b D) :
    ∃ c : L → ℝ, (∀ i, 0 ≤ c i) ∧ c b = 0 ∧ ∀ x : L → ℝ,
      D (scalarInput x) = exp (x b) * ∑ i, (x b - x i) * c i := by
  obtain ⟨c,hc,v⟩ := PinRev.sum_of_log r.axis r.axis_mono
  have hb : c b = 0 := by
    have e := v (Pi.single b 1)
    change -D (scalarInput (relative b (Pi.single b 1))) = _ at e
    have a : relative b (Pi.single b 1) = fun _ => 0 := by
      funext i
      by_cases h : i = b <;> simp [relative,h]
    rw [a,r.common,neg_zero] at e
    simpa [Pi.single_apply,ite_mul] using e.symm
  refine ⟨c,hc,hb,fun x => ?_⟩
  let y : L → ℝ := fun i => x i - x b
  have hy : relative b y = y := by
    funext i
    by_cases h : i = b <;> simp [relative,h,y]
  have m := v y
  change -D (scalarInput (relative b y)) = _ at m
  rw [hy] at m
  have e := r.plus (fun _ => x b) y
  rw [show (fun _ => x b) + y = x by funext i; simp [y],r.common,mul_zero,add_zero] at e
  rw [e,← neg_neg (D (scalarInput y)),m,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← neg_mul]; simp [y]

end OrderFamily
