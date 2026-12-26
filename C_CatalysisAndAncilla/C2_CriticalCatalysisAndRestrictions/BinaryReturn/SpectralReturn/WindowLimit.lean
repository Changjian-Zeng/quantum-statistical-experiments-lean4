import SpectralReturn.WindowBound

noncomputable section
namespace SpectralReturn
open LatticeReturn AuxiliaryRadius Real Filter Topology
set_option maxHeartbeats 1200000

variable {q r z : ℝ} {N : ℕ → ℕ} {x : ℕ → ℝ}

theorem grid_phase_continuous (q : ℝ) (k : ℤ) : Continuous (fun r => psi (q*(k:ℝ)+r)) := by
  unfold psi
  have h : Continuous (fun r : ℝ => exp ((q*(k:ℝ)+r)/2) + exp (-((q*(k:ℝ)+r)/2))) := by
    fun_prop
  exact continuous_const.div h (fun _ => (add_pos (exp_pos _) (exp_pos _)).ne')

theorem smooth_limit (E : Step) (hq : 0 < q) (hn : Tendsto N atTop atTop)
    (hz : Tendsto (fun n => (gridIndex q (x n):ℝ)/√(N n:ℝ)) atTop (𝓝 z))
    (hr : Tendsto (fun n => gridPhase q (x n)) atTop (𝓝 r)) :
    Tendsto (fun n => √(N n:ℝ) * smooth E q (N n) (x n)) atTop
      (𝓝 (curve (E.variance 0) z * (gridWeight q r / √(2*π)))) := by
  obtain ⟨B,hB,bd⟩ := E.local_bound N (fun _ => 0) 0 hn tendsto_const_nhds
  let v := E.variance 0
  have hv : 0 < v := E.variance_pos _
  let c := exp (-(z^2)/(2*v)) / √(2*π*v)
  let f := fun n (k : ℤ) => √(N n:ℝ) * E.mass 0 (N n) (gridIndex q (x n)+k) *
    psi (q*(k:ℝ)+gridPhase q (x n))
  have lim (k : ℤ) : Tendsto (fun n => f n k) atTop (𝓝 (c * psi (q*(k:ℝ)+r))) := by
    have ht : Tendsto (fun n => √(N n:ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp (Far.real_top hn)
    have hk := hz.add ((tendsto_const_nhds (x:=(k:ℝ))).div_atTop ht)
    have p := E.local_limit N (fun _ => 0) (fun n => gridIndex q (x n)+k) 0 z hn
      tendsto_const_nhds (by
        simpa only [Step.mu_zero,mul_zero,sub_zero,Int.cast_add,add_div,add_zero] using hk)
    exact p.mul ((grid_phase_continuous q k).continuousAt.tendsto.comp hr)
  have dom : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ B * gridTail q k := by
    filter_upwards [bd] with n hb
    exact grid_bound E hq _ hB hb
  have h := tendsto_tsum_of_dominated_convergence ((grid_tail_sum hq).mul_left B) lim dom
  rw [tsum_mul_left] at h
  simp only [smooth_series]
  convert h using 2
  change curve v z * (gridWeight q r / √(2*π)) = c * gridWeight q r
  dsimp [c]
  rw [curve,sub_eq_add_neg,exp_add,neg_div,exp_neg,exp_half,exp_log hv,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π),neg_div]
  ring

theorem grid_index_limit (hq : 0 < q) (hn : Tendsto N atTop atTop)
    (hz : Tendsto (fun n => x n/√(N n:ℝ)) atTop (𝓝 z))
    (hr : Tendsto (fun n => gridPhase q (x n)) atTop (𝓝 r)) :
    Tendsto (fun n => (gridIndex q (x n):ℝ)/√(N n:ℝ)) atTop (𝓝 (-z/q)) := by
  have ht : Tendsto (fun n => √(N n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (Far.real_top hn)
  have h := ((hr.div_atTop ht).sub hz).div_const q
  rw [zero_sub] at h
  refine h.congr fun n => ?_
  rw [← sub_div,gridPhase,add_sub_cancel_right,mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']

theorem gap_limit (C D : Step) (hq : 0 < q) (J : ℝ) (d : ℕ) (hn : Tendsto N atTop atTop)
    (hz : Tendsto (fun n => x n/√(N n:ℝ)) atTop (𝓝 z))
    (hr : Tendsto (fun n => gridPhase q (x n)) atTop (𝓝 r)) :
    Tendsto (fun n => gap C D q J d (N n) (x n)) atTop
      (𝓝 ((exp (-((d:ℝ)*J)) * curve (C.variance 0) (-z/q) - curve (D.variance 0) (-z/q)) *
        (gridWeight q r / √(2*π)))) := by
  have ha := grid_index_limit hq hn hz hr
  have hs := (smooth_limit C hq hn ha hr).const_mul (exp (-((d:ℝ)*J)))
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have hl := scaled_shift (a:=fun n => gridIndex q (x n)) hn d ha
  have ht := (smooth_limit D hq hm hl hr).div (sqrt_shift hn d) one_ne_zero
  rw [div_one] at ht
  rw [sub_mul, mul_assoc]
  refine (hs.sub ht).congr' ?_
  filter_upwards [(Far.real_top hn).eventually (eventually_gt_atTop 0),
    (Far.real_top hm).eventually (eventually_gt_atTop 0)] with n h₁ h₂
  rw [Pi.div_apply,gap]
  field_simp

end SpectralReturn
