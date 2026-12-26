import QuantumDivergenceIdentification.Parameters
import NestRateGauge

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Real Topology Filter
variable {p : ℝ}

theorem H_lip (hp : p ∈ Ioo (0:ℝ) 1) (s : EReal) : LipschitzWith 1 (H s p) := by
  cases s using EReal.rec with
  | top => unfold H; simpa using (LipschitzWith.max
      (LipschitzWith.const (α := ℝ) (0:ℝ)) (LipschitzWith.id (α := ℝ)))
  | bot => unfold H; simpa using (LipschitzWith.min
      (LipschitzWith.const (α := ℝ) (0:ℝ)) (LipschitzWith.id (α := ℝ)))
  | coe s =>
    have h0 : 0 < p := hp.1
    have h1 : 0 < 1-p := by linarith [hp.2]
    by_cases hs : s = 0
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp [H,hs,Real.dist_eq]
      rw [← mul_sub,abs_mul,abs_of_pos h0]
      nlinarith [abs_nonneg (x-y)]
    have d (x : ℝ) : HasDerivAt (H s p)
        (p*exp (s*x)/(1-p+p*exp (s*x))) x := by
      have e := ((hasDerivAt_const x (1-p)).add
        ((((hasDerivAt_id' x).const_mul s).exp).const_mul p)).log (flag_denom hp _).ne'
      convert e.div_const s using 1
      · funext y
        simp [H,hs]
      · simp only [Pi.add_apply]
        field_simp
        ring
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv]
    change ‖_‖ ≤ (↑(1:NNReal) : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) (flag_denom hp _)),
      div_le_iff₀ (flag_denom hp _)]
    norm_num
    linarith

theorem H_joint (hp : p ∈ Ioo (0:ℝ) 1) :
    Continuous (fun a : ℝ × EReal => H a.2 p a.1) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (H_continuous hp) (H_lip hp)

def curve (s : EReal) (p : middle) := H s p 1

theorem curve_injective : Function.Injective curve := by
  intro s t eq
  have e (p) (hp : p ∈ middle) : H s p 1 = H t p 1 := congrFun eq ⟨p,hp⟩
  have i (p) (hp : p ∈ middle) : w s p 1 = w t p 1 := by
    apply (H_deriv s 1 hp).unique
    exact (H_deriv t 1 hp).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using e q hq)
  have j : second s (1/2) 1 = second t (1/2) 1 := by
    apply (w_deriv s 1 half_mem).unique
    exact (w_deriv t 1 half_mem).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds half_mem] with q hq using i q hq)
  have a := i _ half_mem
  have b := e _ half_mem
  unfold second at j
  rw [a] at j
  cases s using EReal.rec <;> cases t using EReal.rec
  all_goals try rfl
  all_goals try solve | simp [H] at b
  case coe.coe s t =>
    have z0 := z_eq (mul_left_cancel₀ (w_pos t).ne' (neg_inj.mp j))
    simpa using z0
  all_goals
    rename_i r
    have h := w_pos r
    simp only [w,EReal.toReal_top,EReal.toReal_bot,div_zero] at a h
    simp at a h
    linarith

theorem curve_embedding : IsClosedEmbedding curve :=
  (continuous_pi fun p => H_continuous (middle_probability p.property) 1).isClosedEmbedding curve_injective

end QuantumDivergenceIdentification
