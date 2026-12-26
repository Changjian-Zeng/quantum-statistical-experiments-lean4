import SpinLogCount

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 2300000

variable {n h k i j u v : ℕ} {a c s M : ℝ}

theorem counts (hh : 0 < h) (hi : i ≤ h) (hn : h ≤ n)
    (hk : 0 < k) (hu : u ≤ k) (hm : k ≤ n)
    (ha : 0 < a) (ha' : a ≤ 1)
    (bi : |(u:ℝ)-a*i| ≤ 3) (bh : |(k:ℝ)-a*h| ≤ 2) :
    |logCount k u - a*logCount h i| ≤ 8*(1+log (n:ℝ)) := by
  have g := part_comparison hh hi hn hk hu hm ha (by norm_num) bi (by linarith)
  have l := count_error hk hu hm
  have f := count_error hh hi hn
  have o := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  have r := (mul_le_mul_of_nonneg_left f ha.le).trans
    (mul_le_of_le_one_left (by linarith) ha')
  rw [← abs_of_pos ha,← abs_mul] at r
  rw [abs_le] at g l r ⊢
  constructor <;> linarith

theorem complement (hi : i ≤ h) (hu : u ≤ k)
    (bi : |(u:ℝ)-a*i| ≤ 1) (bh : |(k:ℝ)-a*h| ≤ 2) :
    |((k-u:ℕ):ℝ)-a*((h-i:ℕ):ℝ)| ≤ 3 := by
  rw [Nat.cast_sub hu,Nat.cast_sub hi,abs_le]
  rw [abs_le] at bi bh
  constructor <;> linarith

def logSteps (c s : ℝ) (h j i : ℕ) :=
  ∑ t ∈ Finset.range i, log (stepRatio c s h j t)

def overhead (c s M : ℝ) := 16 + 3*(|log c| + |log s| + M)

theorem compare_logs (hc : 0 < c) (hs : 0 < s)
    (hh : 0 < h) (hi : i ≤ h) (hj : j ≤ h) (hn : h ≤ n)
    (hk : 0 < k) (hu : u ≤ k) (hv : v ≤ k) (hm : k ≤ n)
    (ha : 0 < a) (ha' : a ≤ 1) (hM : 0 ≤ M)
    (bi : |(u:ℝ)-a*i| ≤ 1) (bj : |(v:ℝ)-a*j| ≤ 1) (bh : |(k:ℝ)-a*h| ≤ 2)
    (pa : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t)
    (pb : ∀ t : ℕ, t < u → 0 < stepRatio c s k v t)
    (couple : |logSteps c s k v u - a*logSteps c s h j i| ≤ 3*M) :
    |log (AngleCircle.entry c s k u v) - a*log (AngleCircle.entry c s h i j)| ≤
      overhead c s M * (1+log (n:ℝ)) := by
  have p₁ := counts hh hi hn hk hu hm ha ha' (by linarith : |(u:ℝ)-a*i| ≤ 3) bh
  have p₂ := counts hh (Nat.sub_le _ _) hn hk (Nat.sub_le _ _) hm ha ha'
    (complement hi hu bi bh) bh
  have p₃ := counts hh hj hn hk hv hm ha ha' (by linarith : |(v:ℝ)-a*j| ≤ 3) bh
  have p₄ := counts hh (Nat.sub_le _ _) hn hk (Nat.sub_le _ _) hm ha ha'
    (complement hj hv bj bh) bh
  have b := complement hj hv bj bh
  rw [Nat.cast_sub hv,Nat.cast_sub hj] at b
  have l := mul_le_mul_of_nonneg_right b (abs_nonneg (log c))
  have r := mul_le_mul_of_nonneg_right bj (abs_nonneg (log s))
  rw [← abs_mul,abs_le] at l r
  have o := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  have w := mul_nonneg (show 0 ≤ |log c|+|log s|+M by positivity) o
  unfold logSteps at couple
  rw [log_entry_count hc hs hk hu hv pb,log_entry_count hc hs hh hi hj pa,overhead]
  rw [abs_le] at p₁ p₂ p₃ p₄ couple ⊢
  constructor <;> linarith only [p₁,p₂,p₃,p₄,l,r,w,couple,abs_nonneg (log s)]

end SpinLattice
