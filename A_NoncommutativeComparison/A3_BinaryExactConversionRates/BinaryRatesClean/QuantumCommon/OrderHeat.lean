import QuantumCommon.OrderBinom
import QuantumCommon.OrderScaleWalk

/-! Propagation from a summable initial profile.
The estimates are uniform in the location of its maximum. -/
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000

noncomputable def heatSum (f : ℤ → ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ) * f (z + n - 2*k)

theorem heat_step (f : ℤ → ℝ) (n : ℕ) (z : ℤ) :
    heatSum f (n+1) z = heatSum f n (z+1) + heatSum f n (z-1) := by
  let w (k : ℕ) := f (z + (n:ℤ) + 1 - 2*k)
  have e : heatSum f (n+1) z = ∑ k ∈ range (n+1+1), ((n+1).choose k:ℝ)*w k := by
    simp only [heatSum,w,Nat.cast_add,Nat.cast_one,add_assoc]
  have a : heatSum f n (z+1) = ∑ k ∈ range (n+1), (n.choose k:ℝ)*w k := by
    apply sum_congr rfl
    intro i _
    unfold w
    congr 2
    omega
  have b : heatSum f n (z-1) = ∑ k ∈ range (n+1), (n.choose k:ℝ)*w (k+1) := by
    apply sum_congr rfl
    intro i _
    unfold w
    congr 2
    omega
  rw [e,a,b,sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [sum_range_succ (fun k => (n.choose (k+1):ℝ) * w (k+1)) n]
  simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero]
  rw [sum_range_succ' (fun k => (n.choose k:ℝ) * w k) n]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

theorem heat_iterate (f : ℕ → ℤ → ℝ) {a : ℝ} (ha : 0 < a)
    (h : ∀ n z, f (n+1) z ≤ a * (f n (z+1) + f n (z-1))) (n : ℕ) (z : ℤ) :
    f n z ≤ a^n * heatSum (f 0) n z := by
  induction n generalizing z with
  | zero => simp [heatSum]
  | succ n ih =>
    apply (h n z).trans
    rw [heat_step,pow_succ',mul_assoc,mul_add (a^n)]
    exact mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) ha.le

theorem heat_sum_bound (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z)
    {b : ℝ} (hs : ∀ S : Finset ℤ, ∑ z ∈ S, f z ≤ b) (n : ℕ) (z : ℤ) :
    √((n:ℝ)+1) * heatSum f n z ≤ (2:ℝ)^n * b := by
  let j (k : ℕ) : ℤ := z + n - 2*k
  have e : ∑ k ∈ range (n+1), f (j k) ≤ b := by
    have h := hs ((range (n+1)).image j)
    rwa [sum_image (by intro a _ c _ eq; unfold j at eq; omega : Set.InjOn j (range (n+1)))] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^n))
  rw [heatSum,mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (point_walk_bound n k) (hf _)

theorem heat_dimension (f : ℕ → ℤ → ℝ)
    (h : ∀ n z, f (n+1) z ≤ (2/5) * (f n (z+1) + f n (z-1)))
    {d w : ℝ} {m : ℕ} {z : ℤ} (hp : 0 < f 0 z)
    (hf : ∀ i, 0 ≤ f 0 i)
    (hs : ∀ S : Finset ℤ, ∑ i ∈ S, f 0 i ≤ 8 * d * f 0 z)
    (he : w * f 0 z ≤ f m z) :
    √((m:ℝ)+1) * w ≤ (4/5)^m * (8*d) := by
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  calc
    _ ≤ √((m:ℝ)+1) * ((2/5)^m * heatSum (f 0) m z) :=
      mul_le_mul_of_nonneg_left (he.trans (heat_iterate f (by norm_num) h m z)) (by positivity)
    _ = (2/5)^m * (√((m:ℝ)+1) * heatSum (f 0) m z) := by ring
    _ ≤ (2/5)^m * (2^m * (8*d*f 0 z)) :=
      mul_le_mul_of_nonneg_left (heat_sum_bound (f 0) hf hs m z) (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]; ring

end QuantumCommon
