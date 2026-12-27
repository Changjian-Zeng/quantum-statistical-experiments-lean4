import DcStep

namespace DirectionalCalibration
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem batch_ratio (k N : ℕ) (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (hN : r ≤ 2 * (N : ℝ) * d) :
    (↑(k / N) : ℝ) + 1 ≤ (2 / r + 1) * ((k : ℝ) * d + 1) := by
  have hk : (↑(k / N) : ℝ) * N ≤ k := by exact_mod_cast Nat.div_mul_le_self k N
  have hq : (↑(k / N) : ℝ) ≤ 2 / r * ((k : ℝ) * d) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    calc
      _ ≤ (↑(k / N) : ℝ) * (2 * N * d) :=
        mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = 2 * (((↑(k / N) : ℝ) * N) * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hd) (by norm_num)
  rw [add_mul,mul_add,one_mul,mul_one]
  linarith only [hq, show 0 ≤ (k : ℝ) * d by positivity, show 0 ≤ 2/r by positivity]

theorem linear_batches (X : T → Sq I) (V Y : T → Sq J) (b : ℕ)
    (r : ℝ) (hr : 0 < r) (d : ℝ) (hd : 0 ≤ d) (hs : d ≤ r)
    (h : ∀ l : ℕ, (l : ℝ)*d ≤ r →
      Exact (fun i => tensorPowerMat (X i) b ⊗ₖ tensorPowerMat (V i) l)
        (fun i => tensorPowerMat (Y i) l)) (k : ℕ) :
    ∃ a : ℕ, (a : ℝ) ≤ (b : ℝ)*(2/r+1)*((k : ℝ)*d+1) ∧
      Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
        (fun i => tensorPowerMat (Y i) k) := by
  rcases hd.eq_or_lt with hz | hp
  · subst d
    refine ⟨b,?_,h k (by simpa using hr.le)⟩
    rw [mul_zero,zero_add,mul_one,mul_add,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  let N := ⌊r / d⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr ((le_div_iff₀ hp).mpr (by simpa using hs))
  have hn : (N : ℝ) * d ≤ r := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hn' : r ≤ 2 * (N : ℝ) * d := by
    have hf : r / d < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have he : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (div_le_iff₀ hp).mp (by linarith)
  obtain ⟨a,ha,he⟩ := calibration_batch X V Y b N hN
    (fun l hl => h l ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hd).trans hn)) k
  refine ⟨a,?_,he⟩
  rw [mul_assoc]
  refine (Nat.cast_le (α := ℝ) |>.mpr ha).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (batch_ratio k N r d hr hd hn') (Nat.cast_nonneg _)

end DirectionalCalibration
