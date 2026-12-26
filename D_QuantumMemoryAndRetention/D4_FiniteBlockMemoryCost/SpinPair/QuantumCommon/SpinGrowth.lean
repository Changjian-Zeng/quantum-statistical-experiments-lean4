import QuantumCommon.SpinRatio
import QuantumCommon.AnglePolynomial

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


def spinBarrier (c s : ℝ) (h j i : ℕ) (r : ℝ) : Prop :=
  c*s*(((h:ℝ)-i)*r^2+i) ≤ ((h:ℝ)*s^2-j-(s^2-c^2)*i)*r

variable {c s : ℝ} {h j m : ℕ}

theorem spin_growth (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (hm : m ≤ h) (r : ℕ → ℝ)
    (hr : ∀ i < m, 0 < r i) (hd : ∀ i, i+1 < m → r (i+1) ≤ r i)
    (he : ∀ i < m, spinBarrier c s h j i (r i)) :
    ∀ i ≤ m, 0 < spinCoeff c s h j i ∧
      (i < m → r i*((h:ℝ)-i)*spinCoeff c s h j i ≤
        ((i:ℝ)+1)*spinCoeff c s h j (i+1)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hx : 0 < spinCoeff c s h j 0 := by rw [spin_coeff_zero]; positivity
    refine ⟨hx,fun hi => ?_⟩
    have hh := he 0 hi
    unfold spinBarrier at hh
    rw [Nat.cast_zero] at hh
    simpa only [Nat.cast_zero,sub_zero,zero_add,one_mul] using
      spin_barrier_start hc hs (hr 0 hi) hx.le hh (spin_start hj hu)
  | succ i ih =>
    intro hi
    obtain ⟨hx,hx'⟩ := ih (by omega)
    have hp := hx' hi
    have hh : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast (show i<h by omega))
    have hy : 0 < spinCoeff c s h j (i+1) :=
      pos_of_mul_pos_right ((mul_pos (mul_pos (hr i hi) hh) hx).trans_le hp) (by positivity)
    refine ⟨hy,fun hl => ?_⟩
    apply spin_barrier_step hc hs (hr _ hl) hy.le (he _ hl) _ (spin_step hj hu (by omega))
    rw [Nat.add_sub_cancel, Nat.cast_succ, show (h:ℝ)-((i:ℝ)+1)+1 = (h:ℝ)-i by ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hd _ hl) hh.le) hx.le).trans hp

theorem spin_constant {r : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (hm : m ≤ h) (hr : 0 < r) (hw : c*r ≤ s)
    (he : spinBarrier c s h j m r) :
    ∀ i ≤ m, 0 < spinCoeff c s h j i ∧ (i < m →
      r*((h:ℝ)-i)*spinCoeff c s h j i ≤ ((i:ℝ)+1)*spinCoeff c s h j (i+1)) :=
  spin_growth hc hs hu hj hm (fun _ => r) (fun _ _ => hr) (fun _ _ => le_rfl)
    (fun _i hi => spin_interval hc hs hr hw (Nat.cast_le.mpr hi.le) he)

end QuantumCommon
