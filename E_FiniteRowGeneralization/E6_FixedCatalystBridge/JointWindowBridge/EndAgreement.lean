import OpenEdge

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

theorem continued_agreement (S T : LineData d) (h : S.P = T.P) (z : ℂ) :
    continued S z = continued T z := by
  unfold continued cauchyField
  apply congrArg (fun M : Space d => 1 + M)
  apply integral_congr_ae
  filter_upwards [line_forward_agreement S T h,S.pair.boundary,T.pair.boundary] with t he hs ht
  have eq : S.backward t = T.backward t :=
    Matrix.right_inv_eq_left_inv hs.1 (by rw [he]; exact ht.2.1)
  rw [he,eq]

theorem endRatio_agreement (S T : LineData d) (h : S.P = T.P) : endRatio S = endRatio T := by
  rw [endRatio,endRatio,continued_agreement S T h,continued_agreement S T h]

theorem continued_one (S : LineData d) (h : ∀ u, S.P u = 1) (z : ℂ) :
    continued S z = 1 := by
  have zero : (fun t => (1 - fourier (-1) t * z)⁻¹ • (S.forward t - (S.backward t)ᴴ))
      =ᵐ[circleLaw] fun _ => 0 := by
    filter_upwards [S.pair.jump_ae] with t ht
    have hc : circleData S.P t = 1 := by simp [circleData,edgeField,h]
    rw [ht,hc,sub_self,Matrix.zero_mul,smul_zero]
  rw [continued,cauchyField,integral_congr_ae zero,integral_zero,add_zero]

theorem endRatio_one (S : LineData d) (h : ∀ u, S.P u = 1) : endRatio S = 1 := by
  rw [endRatio,continued_one S h,continued_one S h,conjTranspose_one,Matrix.one_mul]

theorem endRatio_deriv {A B : ℝ → Space d} {X Y : Space d}
    (ha : A 0 = 1) (hb : B 0 = 1)
    (hu : ∀ s, B s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (da : HasDerivAt A X 0) (db : HasDerivAt B Y 0) :
    HasDerivAt (fun s => A s * (B s)ᴴ) (X-Y) 0 := by
  have h := da.mul (inverse_derivative hb db)
  rw [ha,hb,inv_one,Matrix.one_mul,Matrix.mul_one,← sub_eq_add_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  exact congrArg (A s * ·) (Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp (hu s))).symm

end LieMemory
