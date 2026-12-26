import HalfChart
import EdgeRecovery

noncomputable section
namespace LieMemory
open Complex Filter Topology
open scoped Real

theorem strip_reverse_gap {z : ℂ} (hz : |z.re| < 1) :
    1 - ‖stripCoordinate z‖ ≤ π * (1 - |z.re|) := by
  let A := ‖cos (π * z / 4)‖
  let B := ‖sin (π * z / 4)‖
  have h : B < A := strip_sin_lt_cos hz
  have b : 0 ≤ B := norm_nonneg _
  have hA : 0 < A := b.trans_lt h
  have g : 1 ≤ B^2 + A^2 := by
    have p := norm_add_le (sin (π*z/4) ^ 2) (cos (π*z/4) ^ 2)
    rw [sin_sq_add_cos_sq,norm_one,norm_pow,norm_pow] at p
    exact p
  have q : 1 ≤ 2*A^2 := by nlinarith
  have e : A^2 - B^2 ≤ π/2 * (1 - |z.re|) := by
    have t := Real.sin_le (mul_nonneg Real.pi_div_two_pos.le (sub_nonneg.mpr hz.le))
    rw [mul_sub,mul_one,Real.sin_pi_div_two_sub,← abs_of_pos Real.pi_div_two_pos,
      ← abs_mul,Real.cos_abs] at t
    rw [← strip_cos_difference] at t
    unfold A B
    simpa only [abs_mul,abs_of_pos Real.pi_div_two_pos,mul_sub,mul_one] using t
  change 1 - ‖tan (π*z/4)‖ ≤ _
  rw [tan_eq_sin_div_cos,norm_div]
  change 1 - B/A ≤ _
  have a : 1 - B/A ≤ 1 - (B/A)^2 := by
    have t := (div_lt_one hA).mpr h
    nlinarith [div_nonneg b hA.le]
  rw [div_pow] at a
  have t : 0 ≤ 1 - B^2/A^2 := (sub_nonneg.mpr ((div_lt_one hA).mpr h).le).trans a
  have j := mul_le_mul_of_nonneg_right q t
  rw [one_mul,mul_sub,mul_one,mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos hA).ne'] at j
  linarith

theorem halfChart_gap {w : ℂ} (hw : ‖w‖ < 1) :
    1 - ‖w‖ ≤ 2 * π * (1 - |(halfChart w).re|) := by
  have hm := halfChart_mem hw
  have e : (2 * halfChart w - 1).re = 2 * (halfChart w).re - 1 := by
    rw [two_mul,sub_re,add_re,one_re,two_mul]
  have h : |(2 * halfChart w - 1).re| < 1 := by
    rw [e,abs_lt]
    constructor <;> linarith
  have g := strip_reverse_gap h
  rw [strip_halfChart hw,e] at g
  rw [abs_of_pos hm.1]
  have q := mul_le_mul_of_nonneg_left (le_abs_self (2 * (halfChart w).re - 1)) Real.pi_pos.le
  exact g.trans (by nlinarith)

theorem half_ray {z : ℂ} (hz : |z.re| = 1) :
    Tendsto (fun r : ℝ => halfChart (r * stripCoordinate z))
      (𝓝[<] 1) (𝓝 ((z+1)/2)) := by
  have c : Continuous (fun r : ℝ => (r:ℂ) * stripCoordinate z) :=
    Complex.continuous_ofReal.mul_const _
  have h : Tendsto (fun r : ℝ => (r:ℂ) * stripCoordinate z) (𝓝[<] 1)
      (𝓝 (stripCoordinate z)) := by
    simpa only [ofReal_one,one_mul] using (c.continuousWithinAt
      (x := 1) (s := Set.Iio 1)).tendsto
  rw [← halfChart_strip hz.le]
  exact (halfChart_edge_analytic hz).continuousAt.tendsto.comp h

theorem half_right_ray (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun r : ℝ => halfChart (r * stripCoordinate (1 + I*(2*u:ℝ))))
      (𝓝[<] 1) (𝓝[stripCone (1 + I*u) C] (1 + I*u)) := by
  let z := 1 + I*(2*u:ℝ)
  have hz : |z.re| = 1 := by simp [z]
  have eq : (z+1)/2 = 1 + I*u := by unfold z; push_cast; ring
  obtain ⟨L,S,hS,hL⟩ := (halfChart_edge_analytic hz).hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨(L:ℝ) * (2 * π),by positivity,tendsto_nhdsWithin_iff.mpr ⟨eq ▸ half_ray hz,?_⟩⟩
  have c : Continuous (fun r : ℝ => (r:ℂ) * stripCoordinate z) :=
    Complex.continuous_ofReal.mul_const _
  have h : Tendsto (fun r : ℝ => (r:ℂ) * stripCoordinate z) (𝓝[<] 1)
      (𝓝 (stripCoordinate z)) := by
    simpa only [ofReal_one,one_mul] using (c.continuousWithinAt
      (x := 1) (s := Set.Iio 1)).tendsto
  filter_upwards [h.eventually hS,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr h₁ h₀
  have n := stripCoordinate_edge hz
  have e : ‖(r:ℂ)*stripCoordinate z‖ = r := by
    rw [norm_mul,n,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos h₀]
  have v : ‖(r:ℂ)*stripCoordinate z‖ < 1 := e.trans_lt h₁
  have m := halfChart_mem v
  have a := hL.dist_le_mul _ hr _ (mem_of_mem_nhds hS)
  have d : ‖(r:ℂ)*stripCoordinate z - stripCoordinate z‖ = 1 - r := by
    rw [← sub_one_mul,norm_mul,n,mul_one,← ofReal_one,← ofReal_sub,norm_real,
      Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h₁),neg_sub]
  rw [dist_eq_norm,dist_eq_norm,halfChart_strip hz.le,eq,d] at a
  have b := halfChart_gap v
  rw [e] at b
  exact ⟨by rw [abs_of_pos m.1]; exact m.2,
    a.trans ((mul_le_mul_of_nonneg_left b L.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)⟩

theorem half_left_ray (u : ℝ) :
    Tendsto (fun r : ℝ => halfChart (r * stripCoordinate (-1 + I*(2*u:ℝ))))
      (𝓝[<] 1) (𝓝 (I*u)) := by
  have h := half_ray (z := -1 + I*(2*u:ℝ)) (by simp)
  rwa [show (-1 + I*(2*u:ℝ)+1)/2 = I*u by push_cast; ring] at h

end LieMemory
