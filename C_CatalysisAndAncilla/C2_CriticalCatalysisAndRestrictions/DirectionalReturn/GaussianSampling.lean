import GaussianWitness
import GaussianWindow

noncomputable section
namespace GaussianRange
open Set Real Filter Topology LatticeReturn
set_option maxHeartbeats 1500000
variable {C D : Step} {B R ε : ℝ}

def root := √(2*π)
theorem root_pos : 0 < root := by unfold root; positivity

def floorGrid (z : ℝ) (n : ℕ) : ℤ := ⌊z*√(n:ℝ)⌋

theorem floor_limit {z : ℕ → ℝ} {N : ℕ → ℕ} {x : ℝ} (hn : Tendsto N atTop atTop)
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => (floorGrid (z n) (N n):ℝ)/√(N n:ℝ)) atTop (𝓝 x) := by
  have top := tendsto_sqrt_atTop.comp (Far.real_top hn)
  have z₁ := hz.sub top.inv_tendsto_atTop
  rw [sub_zero] at z₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z₁ hz
  · filter_upwards [top.eventually (eventually_gt_atTop 0)] with n h
    change 0 < √(N n:ℝ) at h
    simp only [Pi.inv_apply,Function.comp_apply]
    rw [le_div_iff₀ h,sub_mul,inv_mul_cancel₀ h.ne']
    exact (Int.sub_one_lt_floor _).le
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with n h
  exact (div_le_iff₀ h).mpr (Int.floor_le _)

theorem uniform_sample (C D : Step) (B R : ℝ) (d : ℕ) (hp : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ R →
      kernel (C.variance 0) (D.variance 0) B z - ε ≤
        root * √(n:ℝ) * (C.mass 0 n (floorGrid z n) -
          exp B * D.mass 0 (n-d) (floorGrid z n)) := by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push Not at bad
  choose M hM z hz fail using bad
  have p : ∀ n, z n ∈ Icc (-R) R := fun i => abs_le.mp (hz i)
  obtain ⟨x,_,φ,hφ,t⟩ := isCompact_Icc.tendsto_subseq p
  let N := M ∘ φ
  let a := fun n => floorGrid (z (φ n)) (N n)
  have hn : Tendsto N atTop atTop := (tendsto_atTop_mono hM tendsto_id).comp hφ.tendsto_atTop
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have ha : Tendsto (fun n => (a n:ℝ)/√(N n:ℝ)) atTop (𝓝 x) := floor_limit hn t
  have f := GaussianCuts.center_limit C hn ha
  have g := GaussianCuts.center_limit D hm (scaled_shift hn d ha)
  have h := (f.sub ((g.div (sqrt_shift hn d) one_ne_zero).const_mul (exp B))).const_mul root
  rw [div_one] at h
  have e : root * (AuxiliaryRadius.curve (C.variance 0) x / √(2*π) -
      exp B * (AuxiliaryRadius.curve (D.variance 0) x / √(2*π))) =
      kernel (C.variance 0) (D.variance 0) B x := by
    change root * (profile _ x / root - exp B * (profile _ x / root)) =
      profile _ x - exp B * profile _ x
    have := root_pos
    field_simp
  rw [e] at h
  have g₁ := ((kernel_cont (C.variance 0) (D.variance 0) B).continuousAt.tendsto.comp t).sub_const ε
  obtain ⟨n,hh,hu,hv⟩ := ((g₁.eventually_lt h (sub_lt_self _ hp)).and
    (((Far.real_top hn).eventually (eventually_gt_atTop 0)).and
    ((Far.real_top hm).eventually (eventually_gt_atTop 0)))).exists
  have hp' := (sqrt_pos.mpr hu).ne'
  have hq' := (sqrt_pos.mpr hv).ne'
  apply (fail (φ n)).not_ge
  simp only [Function.comp_apply,Pi.div_apply] at hh
  apply le_of_lt
  convert hh using 1
  change root * √(N n:ℝ) * (C.mass 0 (N n) (a n) - exp B * D.mass 0 (N n-d) (a n)) = _
  field_simp
  <;> ring

theorem floor_shift {n : ℕ} (hn : 0 < (n:ℝ)) (x : ℝ) (i : ℤ) :
    floorGrid (x - (i:ℝ)/√(n:ℝ)) n = floorGrid x n - i := by
  rw [floorGrid,sub_mul,div_mul_cancel₀ _ (sqrt_pos.mpr hn).ne',Int.floor_sub_intCast]
  rfl

end GaussianRange