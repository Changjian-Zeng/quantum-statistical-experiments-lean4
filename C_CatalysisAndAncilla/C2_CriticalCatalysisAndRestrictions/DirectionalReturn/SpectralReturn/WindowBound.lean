import SpectralReturn.WindowSeries

noncomputable section
namespace SpectralReturn
open LatticeReturn Real Filter Topology
set_option maxHeartbeats 1200000

variable {q B : ℝ} {n : ℕ}

theorem grid_bound (E : Step) (hq : 0 < q) (x : ℝ) (hb : 0 < B)
    (hn : ∀ k : ℤ, √(n:ℝ) * E.mass 0 n k ≤ B) (k : ℤ) :
    ‖√(n:ℝ) * E.mass 0 n (gridIndex q x + k) * psi (q * (k:ℝ) + gridPhase q x)‖ ≤
      B * gridTail q k := by
  have hp := E.mass_nonneg 0 n (gridIndex q x + k)
  have ht := grid_psi_pos (q * (k:ℝ) + gridPhase q x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (hn _) (grid_psi_tail hq (grid_phase_bound hq x) k) ht.le hb.le

theorem smooth_nonnegative (E : Step) (q : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ smooth E q n x := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => (E.pos _).le) (grid_psi_pos _).le

theorem smooth_bounded (E : Step) (hq : 0 < q) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, √(n:ℝ) * smooth E q (n-d) x ≤ M := by
  have hn : Tendsto (fun n : ℕ => n-d) atTop atTop := tendsto_sub_atTop_nat d
  obtain ⟨B,hB,bd⟩ := E.local_bound _ (fun _ => 0) 0 hn tendsto_const_nhds
  let M := ∑' k : ℤ, B * gridTail q k
  have hs := (grid_tail_sum hq).mul_left B
  have hp : 0 < M := hs.tsum_pos (fun k => by unfold gridTail; positivity) 0 (by
    unfold gridTail; positivity)
  refine ⟨2*M,by positivity,?_⟩
  have ht := sqrt_shift (N:=fun n : ℕ => n) tendsto_id d
  filter_upwards [bd,ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0] with n hb hsqrt hn'
  intro x
  have h₁ : √((n-d:ℕ):ℝ) * smooth E q (n-d) x ≤ M := by
    rw [smooth_series]
    have b := grid_bound E hq x hB hb
    exact (Summable.of_norm_bounded hs b).tsum_le_tsum
      (fun k => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact b k)) hs
  have h₂ : √(n:ℝ) ≤ 2 * √((n-d:ℕ):ℝ) := by
    have h' := (lt_div_iff₀ (by positivity : 0 < √(n:ℝ))).mp hsqrt
    linarith
  refine (mul_le_mul_of_nonneg_right h₂ (smooth_nonnegative _ _ _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (by norm_num)

theorem gap_lower (C D : Step) (hq : 0 < q) (J : ℝ) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, -M ≤ gap C D q J d n x := by
  obtain ⟨M,hM,bd⟩ := smooth_bounded D hq d
  refine ⟨M,hM,?_⟩
  filter_upwards [bd] with n hn
  intro x
  rw [gap, mul_sub]
  have hp := mul_nonneg (sqrt_nonneg (n:ℝ))
    (mul_nonneg (exp_pos (-((d:ℝ)*J))).le (smooth_nonnegative C q n x))
  linarith [hn x]

end SpectralReturn
