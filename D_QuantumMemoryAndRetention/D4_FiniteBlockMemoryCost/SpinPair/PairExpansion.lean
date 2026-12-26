import PairRecurrence
noncomputable section
namespace SpinPair
open Real Finset
set_option maxHeartbeats 1300000

variable {h i j b w : ℕ} {c s u v : ℝ}

def profile (w t : ℕ) := envelope w t

theorem shift_up (H B : ℝ) (w : ℕ) (S : ℕ → ℝ) :
    ∑ t ∈ range (w+1), envelope w t * arm H (B+t) * S (t+1) =
      ∑ t ∈ range (w+1), envelope w ((t:ℝ)-1) * arm H (B+t-1) * S t := by
  rw [sum_range_succ,sum_range_succ' w (f := fun t =>
    envelope w ((t:ℝ)-1) * arm H (B+t-1) * S t)]
  simp [envelope,← add_assoc]

theorem shift_down (H B : ℝ) (w : ℕ) (S : ℕ → ℝ) :
    ∑ t ∈ range (w+1), envelope w t * arm H (B+t-1) * S (t-1) =
      ∑ t ∈ range (w+1), envelope w ((t:ℝ)+1) * arm H (B+t) * S t := by
  rw [sum_range_succ',sum_range_succ w (f := fun t =>
    envelope w ((t:ℝ)+1) * arm H (B+t) * S t)]
  simp [envelope,← add_assoc]

def residual (c s H B W y t : ℝ) : ℝ :=
  (H*s^2-(s^2-c^2)*(B+t)-H*y)*envelope W t -
    s*c*(arm H (B+t-1)*envelope W (t-1) + arm H (B+t)*envelope W (t+1))

theorem expansion_identity (hu : c^2+s^2=1) (hb : 0 < b) (hf : b+w < h) (hj : j ≤ h)
    (y : ℝ) :
    ((j:ℝ)-h*y)*expansion c s h j b w (profile w) =
      expansion c s h j b w (fun t => residual c s h b w y t) := by
  let S (t : ℕ) := coeff c s h (b+t) j
  let U (t : ℕ) := envelope w t * arm h ((b:ℝ)+t) * S (t+1)
  let D (t : ℕ) := envelope w t * arm h ((b:ℝ)+t-1) * S (t-1)
  let E (t : ℕ) := ((h:ℝ)*s^2-(s^2-c^2)*((b:ℝ)+t)-h*y)*envelope w t*S t
  have point (t : ℕ) (ht : t ∈ range (w+1)) :
      ((j:ℝ)-h*y)*(profile w t * S t) = E t - s*c*(U t+D t) := by
    have l := mem_range.mp ht
    have r := tridiagonal hu (show 0 < b+t by omega) (by omega) hj
    rw [Nat.cast_add] at r
    unfold profile E U D S
    by_cases q : t = 0
    · subst t
      simp [envelope]
    rw [show b+(t-1)=b+t-1 by omega,← Nat.add_assoc]
    linear_combination envelope w t*r
  unfold expansion
  change ((j:ℝ)-h*y)*(∑ t ∈ range (w+1), profile w t * S t) = _
  rw [mul_sum,sum_congr rfl point,sum_sub_distrib,← mul_sum,sum_add_distrib]
  unfold U D
  rw [shift_up,shift_down,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold E S residual
  ring

theorem spectral_variance (hu : c^2+s^2=1) (hb : 0 < b) (hf : b+w < h) (y : ℝ) :
    ∑ j : Fin (h+1), ((((j.val:ℝ)-h*y)*expansion c s h j.val b w (profile w))^2) =
      ∑ t ∈ range (w+1), (residual c s h b w y t)^2 := by
  simp_rw [fun j : Fin (h+1) => expansion_identity hu hb hf (Nat.le_of_lt_succ j.isLt) y]
  exact parseval hu hf.le _

end SpinPair
