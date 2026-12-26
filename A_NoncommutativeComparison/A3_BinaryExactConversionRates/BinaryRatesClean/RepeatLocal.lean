import RepeatOrder
import RepeatLength

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {m n : ℕ}

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L} {z K θ : ℝ}

theorem local_add (p : LocalRays c X Y z K θ m) (q : LocalRays c X Y z K θ n) :
    LocalRays c X Y z K θ (m+n) := by
  intro x hx
  obtain ⟨U,s,hu,hs,lu,wu,au⟩ := p x hx
  obtain ⟨V,t,hv,ht,lv,wv,av⟩ := q x hx
  refine ⟨repeatMap U V,fun i => s i * t i,repeat_contraction hu hv,
    fun i => mul_nonneg (hs i) (ht i),fun i => repeat_order (X.hp i) (lu i) (lv i),?_,?_⟩
  · have e : weightFactor c (fun i => s i * t i) = weightFactor c s * weightFactor c t := by
      unfold weightFactor
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (hs i) (ht i)
    rw [e,Nat.cast_add,add_mul,Real.exp_add]
    have a : 0 ≤ weightFactor c t := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht i) _
    exact (mul_le_mul_of_nonneg_right wu.le a).trans_lt
      (mul_lt_mul_of_pos_left wv (Real.exp_pos _))
  · rw [repeat_length,Nat.cast_add,mul_add,Real.exp_add]
    exact (mul_lt_mul_of_pos_right au (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left av.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem repeat_local (p : LocalRays c X Y z K θ m) (n : ℕ) (hn : 0 < n) :
    LocalRays c X Y z K θ (m*n) := by
  induction n,hn using Nat.le_induction with
  | base => simpa only [Nat.mul_one] using p
  | succ k _ ih =>
    rw [Nat.mul_succ]
    exact local_add ih p

end NearForms
#print axioms NearForms.local_add
#print axioms NearForms.repeat_local