import GaussianSampling
import GaussianTest

noncomputable section
namespace GaussianRange
open Real Filter Topology LatticeReturn GaussianCuts Finset
set_option maxHeartbeats 2000000

def sumAt (E : Step) (n : ℕ) (t : ℤ) (g : ℤ → ℝ) :=
  average E n (fun j => g (t-j))

def slice (E : Step) (n : ℕ) (t : ℤ) (g : ℤ → ℝ) (D : Finset ℤ) :=
  ∑ i ∈ D, E.mass 0 n (t-i) * g i

theorem truncated (E : Step) (n : ℕ) (t : ℤ) (g : ℤ → ℝ) (D : Finset ℤ) :
    slice E n t g D =
      ∑ w : Fin n → E.I, (∏ j, E.p (w j)) *
        (if t-E.value w ∈ D then g (t-E.value w) else 0) := by
  unfold slice
  simp only [Step.mass,Finset.sum_mul,Step.prob_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [show ∀ a b : ℤ, a = t-b ↔ t-a = b by intros; omega]
  simp [mul_ite]

theorem inside (E : Step) (n : ℕ) (t : ℤ) (g : ℤ → ℝ) (D : Finset ℤ)
    (hg : ∀ i, 0 ≤ g i) : slice E n t g D ≤ sumAt E n t g := by
  rw [truncated,sumAt,average]
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (by split <;> first | exact le_rfl | apply hg)
    (Finset.prod_nonneg fun _ _ => (E.pos _).le)

theorem outside (E : Step) (n : ℕ) (t : ℤ) (g : ℤ → ℝ) (D : Finset ℤ)
    {B c : ℝ} (hc : 0 ≤ c) (hg : ∀ i, i ∉ D → exp B * g i ≤ c) :
    exp B * sumAt E n t g ≤ exp B * slice E n t g D + c := by
  have e : ∑ w : Fin n → E.I, ∏ j, E.p (w j) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => E.I) (fun _ i => E.p i)]
    simp [E.total]
  rw [truncated,sumAt,average,Finset.mul_sum,Finset.mul_sum,
    show c = ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * c by rw [← Finset.sum_mul,e,one_mul],
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have p := Finset.prod_nonneg (s:=Finset.univ) (fun j _ => (E.pos (w j)).le)
  split
  · exact le_add_of_nonneg_right (mul_nonneg p hc)
  · rename_i h
    rw [mul_zero,mul_zero,zero_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg _ h) p

variable {C D : Step} {B ε : ℝ}

theorem sampled_gap (g : ℤ → ℝ) (hg : ∀ i, 0 ≤ g i) (S : Finset ℤ)
    {n d : ℕ} {x : ℝ} (hn : 0 < (n:ℝ))
    (hw : ε * (∑ i ∈ S, g i) ≤ ∑ i ∈ S,
      g i * kernel (C.variance 0) (D.variance 0) B (x-(i:ℝ)/√(n:ℝ)))
    (hu : ∀ i ∈ S, kernel (C.variance 0) (D.variance 0) B (x-(i:ℝ)/√(n:ℝ)) - ε/2 ≤
      root * √(n:ℝ) * (C.mass 0 n (floorGrid (x-(i:ℝ)/√(n:ℝ)) n) -
       exp B * D.mass 0 (n-d) (floorGrid (x-(i:ℝ)/√(n:ℝ)) n))) :
    ε/2 * (∑ i ∈ S, g i) ≤ root * √(n:ℝ) *
      (slice C n (floorGrid x n) g S - exp B * slice D (n-d) (floorGrid x n) g S) := by
  let K := fun i : ℤ => kernel (C.variance 0) (D.variance 0) B (x-(i:ℝ)/√(n:ℝ))
  apply le_trans (b := (∑ i ∈ S, g i * K i) - ε/2 * ∑ i ∈ S, g i)
  · unfold K; linarith
  simp only [slice,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have e := hu i hi
  rw [floor_shift hn] at e
  unfold K
  linarith only [mul_le_mul_of_nonneg_left e (hg i)]

def grid (n : ℕ) (s : ℝ) := Finset.Icc (-⌊s * √(n:ℝ)⌋) ⌊s * √(n:ℝ)⌋

theorem grid_mem (n : ℕ) (s : ℝ) (i : ℤ) :
    i ∈ grid n s ↔ |(i:ℝ)| ≤ s * √(n:ℝ) := by
  rw [grid,Finset.mem_Icc,← Int.cast_abs,← Int.le_floor,abs_le]

end GaussianRange