import SpinRecurrence
import QuantumCommon.SpinUnitary

noncomputable section
namespace SpinPair
open Real SpinLattice QuantumCommon Finset
open AngleCircle (normFactor)
set_option maxHeartbeats 1400000

abbrev coeff (c s : ℝ) (h i j : ℕ) := AngleCircle.entry c s h i j
def arm (H x : ℝ) := sqrt ((x+1)*(H-x))

variable {h i j b w : ℕ} {c s u v : ℝ}

theorem right_arm (hi : i < h) (hj : j ≤ h) :
    arm h i * normFactor h (i+1) j = ((i:ℝ)+1)*normFactor h i j := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have he : ((i+1:ℕ):ℝ)/h*(1-(i:ℝ)/h) = ((i:ℝ)+1)*(h-i)/(h:ℝ)^2 := by
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
  have t := norm_step hi hj
  have g : (i:ℝ) < h := by exact_mod_cast hi
  have q : 0 ≤ ((i:ℝ)+1)*(h-i) := mul_nonneg (by positivity) (sub_nonneg.mpr g.le)
  rw [he,sqrt_div q,sqrt_sq hh.le,Nat.cast_add,Nat.cast_one,
    ← mul_div_assoc,← mul_div_assoc] at t
  rw [arm]
  linarith only [(div_left_inj₀ hh.ne').mp t]

theorem left_arm (hi : i < h) (hj : j ≤ h) :
    arm h i * normFactor h i j = ((h:ℝ)-i)*normFactor h (i+1) j := by
  have g : (i:ℝ) < h := by exact_mod_cast hi
  have p : (arm h i)^2 = ((i:ℝ)+1)*(h-i) :=
    sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr g.le))
  apply mul_left_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)
  linear_combination -(arm h i) * right_arm hi hj + normFactor h (i+1) j*p

theorem tridiagonal (hu : c^2+s^2=1) (hi : 0 < i) (hi' : i < h) (hj : j ≤ h) :
    (j:ℝ) * coeff c s h i j =
      ((h:ℝ)*s^2-(s^2-c^2)*i)*coeff c s h i j -
      s*c*arm h i * coeff c s h (i+1) j -
      s*c*arm h ((i:ℝ)-1) * coeff c s h (i-1) j := by
  have l := left_arm (show i-1 < h by omega) hj
  rw [Nat.cast_sub hi,Nat.cast_one,Nat.sub_add_cancel hi] at l
  simp only [coeff,AngleCircle.entry]
  have r := wave_recurrence hu hj hi
  unfold waveCoeff at r
  linear_combination normFactor h i j * r +
    s*c*(AngleCircle.angular c s h j).coeff (i+1) * right_arm hi' hj +
    s*c*(AngleCircle.angular c s h j).coeff (i-1) * l

def envelope (w t : ℝ) := t*(t+1)*(w-t)*(w+1-t)

def expansion (c s : ℝ) (h j b w : ℕ) (F : ℕ → ℝ) :=
  ∑ t ∈ range (w+1), F t * coeff c s h (b+t) j

theorem parseval (hu : c^2+s^2=1) (hf : b+w ≤ h) (F : ℕ → ℝ) :
    ∑ j : Fin (h+1), (expansion c s h j.val b w F)^2 = ∑ t ∈ range (w+1), (F t)^2 := by
  simp only [expansion,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single i]
  · have t := mem_range.mp hi
    have e := spin_entry_gram hu h ⟨b+i,by omega⟩ ⟨b+i,by omega⟩
    rw [ite_eq_left rfl] at e
    change (∑ j : Fin (h+1), coeff c s h (b+i) j * coeff c s h (b+i) j) = 1 at e
    simp_rw [mul_mul_mul_comm (F i) _ (F i),← mul_sum,e,mul_one]
  · intro k hk hki
    have u := mem_range.mp hi
    have v := mem_range.mp hk
    have e := spin_entry_gram hu h ⟨b+k,by omega⟩ ⟨b+i,by omega⟩
    rw [ite_eq_right (by intro he; apply hki; have := congrArg Fin.val he; dsimp at this; omega)] at e
    change (∑ j : Fin (h+1), coeff c s h (b+k) j * coeff c s h (b+i) j) = 0 at e
    simp_rw [mul_mul_mul_comm (F k) _ (F i),← mul_sum,e,mul_zero]
  · intro e
    exact (e hi).elim

end SpinPair
