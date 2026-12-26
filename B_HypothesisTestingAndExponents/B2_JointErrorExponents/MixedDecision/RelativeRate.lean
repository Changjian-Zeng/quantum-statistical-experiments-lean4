import VariableWeights
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

def slow (w : ℕ → I → ℝ) :=
  (∀ n i, 0 < w n i) ∧ ∀ i, Tendsto (fun n : ℕ => log (w n i) / n) atTop (𝓝 0)

theorem slow_bounds {w : ℕ → I → ℝ} (hw : slow w) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ i, exp (-d*n) ≤ w n i ∧ w n i ≤ exp (d*n) := by
  rw [eventually_all]
  intro i
  filter_upwards [(hw.2 i).eventually (Ioo_mem_nhds (neg_lt_zero.mpr hd) hd),
    eventually_gt_atTop 0] with n hn hp
  have h : 0 < (n:ℝ) := by exact_mod_cast hp
  exact ⟨(exp_le_exp.mpr ((lt_div_iff₀ h).mp hn.1).le).trans_eq (exp_log (hw.1 n i)),
    (log_le_iff_le_exp (hw.1 n i)).mp ((div_lt_iff₀ h).mp hn.2).le⟩

omit [Fintype I] in
theorem fixed_slow {w : I → ℝ} (hw : ∀ i, 0 < w i) : slow (fun _ => w) := by
  refine ⟨fun _ => hw,fun i => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv,mul_zero] using h.const_mul (log (w i))

variable [LinearOrder I] [Nontrivial I] {p : I → H → ℝ}

theorem relative_diagonal (hp : ∀ i x, 0 < p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (hd : Function.Injective p) :
    ∃ C > 0, leastChernoff p C ∧ ∃ d > 0, ∀ w : ℕ → I → ℝ, slow w →
      ∀ᶠ n : ℕ in atTop, |optimum (weighted (w n)) (error (copies (states p) n)) -
        pairSum (copies (states p) n) (w n)| ≤
        exp (-d*n) * pairSum (copies (states p) n) (w n) := by
  obtain ⟨C,hc,hleast⟩ := least_exists hp ht hd
  obtain ⟨r,hr,gap⟩ := strict_exponent hp hd hleast.1
  let d := (r-C)/5
  have dp : 0 < d := by unfold d; linarith
  have hv : table p := ⟨fun i x => (hp i x).le,ht⟩
  obtain ⟨m,hm,h⟩ := pair_sum_lower hp ht hd hleast dp (w := fun _ => 1) (fun _ => one_pos)
  have gain : C+3*d < r-d := by unfold d; linarith
  refine ⟨C,hc,hleast,d,dp,fun w hw => ?_⟩
  filter_upwards [slow_bounds hw dp, h, absorb (c := count I) gain hm] with n hn h1 h2
  have nn (i) := (hw.1 n i).le
  have up := weights_above hv hp gap n nn (exp_pos _).le (fun i => (hn i).2)
  have lo := weights_below hv n nn (exp_pos _).le (fun i => (hn i).1)
  refine up.trans ?_
  calc
    _ = count I * exp (-(r-d)*n) := by
      rw [mul_left_comm,← exp_add]
      congr 2
      ring
    _ ≤ m * exp (-(C+3*d)*n) := h2
    _ = exp (-d*n) * (exp (-d*n) * (m * exp (-(C+d)*n))) := by
      rw [mul_left_comm _ m, mul_left_comm _ m,← exp_add,← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans lo) (exp_pos _).le

theorem fixed_relative (hp : ∀ i x, 0 < p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (hd : Function.Injective p) :
    ∃ d > 0, ∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∀ᶠ n : ℕ in atTop, |optimum (weighted w) (error (copies (states p) n)) -
        pairSum (copies (states p) n) w| ≤ exp (-d*n) * pairSum (copies (states p) n) w := by
  obtain ⟨_,_,_,d,h,e⟩ := relative_diagonal hp ht hd
  exact ⟨d,h,fun _ hw => e _ (fixed_slow hw)⟩

end MultipleDecisions
