import SpinScaling

noncomputable section
namespace SpinLattice
set_option maxHeartbeats 1000000

theorem rescale_fraction (n m t : ℕ) :
    0 ≤ (m:ℝ)/n*t - rescale n m t ∧ (m:ℝ)/n*t - rescale n m t < 1 := by
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact ⟨sub_nonneg.mpr (rescale_le n m t),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

theorem rescale_step {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (t : ℕ) :
    rescale n m (t+1) = rescale n m t ∨ rescale n m (t+1) = rescale n m t+1 := by
  have hl : 0 ≤ (m:ℝ)/n := by positivity
  have hu : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hm)
  obtain ⟨a,b⟩ := rescale_fraction n m t
  obtain ⟨c,d⟩ := rescale_fraction n m (t+1)
  rw [Nat.cast_succ] at c d
  have g : (rescale n m t:ℝ) < rescale n m (t+1)+1 := by linarith
  have f : (rescale n m (t+1):ℝ) < rescale n m t+2 := by linarith
  have g' : rescale n m t < rescale n m (t+1)+1 := by exact_mod_cast g
  have f' : rescale n m (t+1) < rescale n m t+2 := by exact_mod_cast f
  omega

theorem scale_sum {n m h i : ℕ} {M : ℝ} {x y : ℕ → ℝ}
    (hn : 0 < n) (hm : m ≤ n) (hh : 0 < h) (hi : i ≤ h) (hM : 0 ≤ M)
    (s : ∀ t < i, |x (t+1) - x t| ≤ M/h)
    (t : ∀ t < i, |y (rescale n m t) - x t| ≤ M/h) (endx : |x i| ≤ M) :
    |(∑ u ∈ Finset.range (rescale n m i), y u) -
      ((m:ℝ)/n)*(∑ u ∈ Finset.range i, x u)| ≤ 3*M := by
  let a := (m:ℝ)/n
  let k := rescale n m
  let f := fun j : ℕ => a*j - (k j:ℝ)
  let E := fun j : ℕ => (∑ u ∈ Finset.range (k j), y u) -
    a*(∑ u ∈ Finset.range j, x u) + f j*x j
  have frac (j : ℕ) : |f j| ≤ 1 := by
    obtain ⟨l,r⟩ := rescale_fraction n m j
    exact (abs_of_nonneg l).trans_le r.le
  have jump (j : ℕ) (hj : j < i) : |E (j+1)-E j| ≤ 2*(M/h) := by
    have fe : f (j+1) = f j+a-((k (j+1):ℝ)-k j) := by
      unfold f
      rw [Nat.cast_succ]
      ring
    have g := (show |f (j+1)*(x (j+1)-x j)| ≤ M/h by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (frac _)).trans (s j hj))
    have d : k (j+1) = k j ∨ k (j+1) = k j + 1 := rescale_step hn hm j
    rcases d with q|q
    · have eq : E (j+1)-E j = f (j+1)*(x (j+1)-x j) := by
        unfold E
        rw [Finset.sum_range_succ,fe,q]
        ring
      rw [eq]
      linarith [show 0 ≤ M/h by positivity]
    · have eq : E (j+1)-E j =
          y (k j)-x j + f (j+1)*(x (j+1)-x j) := by
        unfold E
        rw [fe,q,Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
        ring
      rw [eq,two_mul]
      exact (abs_add_le _ _).trans (add_le_add (t j hj) g)
  have bounded : ∀ j : ℕ, j ≤ i → |E j| ≤ (j:ℝ)*(2*(M/h)) := by
    intro j
    induction j with
    | zero => intro; simp [E,f,k,rescale]
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (by
        calc
          |E (j+1)| = |E j + (E (j+1)-E j)| := by rw [add_sub_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ih (by omega)) (jump j hj)))
  have e := (bounded i le_rfl).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) (by positivity))
  have c : (h:ℝ)*(2*(M/h)) = 2*M := by field_simp
  rw [c] at e
  have g : |f i*x i| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (frac _)).trans endx
  have r := (abs_le.mp e)
  unfold E k a at r
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp g])

end SpinLattice
