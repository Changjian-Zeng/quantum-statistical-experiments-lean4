import ModeEval
import DiskSeries

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator
variable {d : ℕ}

def diskReadMode (d : ℕ) (n : ℕ) :
    (Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d :=
  (modeRead d).comp (ContinuousLinearMap.pi fun i =>
    (boundaryShift (1 - (n : ℤ))).comp (ContinuousLinearMap.proj i))

theorem diskReadMode_bound (d n : ℕ) : ‖diskReadMode d n‖ ≤ ‖modeRead d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖modeRead d (fun i => boundaryShift (1 - (n : ℤ)) (f i))‖ ≤ _
  refine ((modeRead d).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr ?_) (norm_nonneg _))
  intro i
  refine le_trans ?_ (norm_le_pi_norm f i)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [shift_ae (1 - (n : ℤ)) (f i)] with t ht
  rw [ht,norm_smul,show ‖fourier (1 - (n : ℤ)) t‖ = 1 from Circle.norm_coe _,one_mul]

theorem diskReadMode_eq {f : Fin d → BoundarySpace (Fiber d)} {H : BoundaryCircle → Space d}
    (hf : ∀ᵐ t ∂circleLaw, boundaryColumns f t = (H t)ᵀ) (n : ℕ) (i j : Fin d) :
    diskReadMode d n f i j = fourierCoeff (fun t => H t i j) (n : ℤ) := by
  change modeRead d (fun k => boundaryShift (1 - (n : ℤ)) (f k)) i j = _
  rw [modeRead_apply,shift_add,show (-1 : ℤ) + (1 - (n:ℤ)) = -(n : ℤ) by omega,
    shift_integral,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [hf,circle_base_ae (unitColumn j)] with t ht hj
  rw [hj,column_inner,smul_eq_mul]
  exact congrArg (fourier (-(n:ℤ)) t * ·) (congrArg (fun m : Space d => m j i) ht)

def diskRead (d : ℕ) (z : ℂ) :
    (Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d :=
  ∑' n : ℕ, z ^ n • diskReadMode d n

theorem diskRead_summable (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ n • diskReadMode d n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖modeRead d‖)
  intro n
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (diskReadMode_bound d n) (by positivity)

theorem diskRead_analytic (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (diskRead d) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have hd : DifferentiableOn ℂ (diskRead d) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (w : ℂ) => w ^ n • diskReadMode d n)
      ((summable_geometric_of_lt_one ((norm_nonneg z).trans hzr.le) hr).mul_right
        ‖modeRead d‖) (fun _ => by fun_prop) Metric.isOpen_ball
    intro n w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    rw [norm_smul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (diskReadMode_bound d n)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg z).trans hzr.le) _)
  exact hd.analyticOnNhd Metric.isOpen_ball z (by rwa [Metric.mem_ball,dist_zero_right])

theorem diskRead_eq {f : Fin d → BoundarySpace (Fiber d)} {H : BoundaryCircle → Space d}
    (hf : ∀ᵐ t ∂circleLaw, boundaryColumns f t = (H t)ᵀ) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRead d z f = diskMatrix H z := by
  apply Matrix.ext
  intro i j
  let e : ((Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d) →L[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ (Space d) f)
  change e (∑' n : ℕ, z ^ n • diskReadMode d n) =
    ∑' n : ℕ, fourierCoeff (fun t => H t i j) (n:ℤ) * z ^ n
  rw [e.map_tsum (diskRead_summable d hz)]
  apply tsum_congr
  intro n
  rw [map_smul,smul_eq_mul,mul_comm,← diskReadMode_eq hf n i j]
  rfl

end LieMemory
