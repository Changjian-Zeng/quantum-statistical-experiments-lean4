import ShiftModel
import ShiftControl

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c γ : ℝ} {T : Matrix O O ℂ}

theorem Model.dilate (a : Model X Y E U V T p q α r δ) :
    r < 1 ∧ ∃ β : ℝ, 0 < β ∧ β*(1-r) = α ∧ β*(1+r)+6*r < 1 := by
  have w : r < 1 := by linarith only [a.free,a.scale]
  have z := sub_pos.mpr w
  refine ⟨w,α/(1-r),div_pos a.scale z,div_mul_cancel₀ _ z.ne',?_⟩
  rw [← lt_sub_iff_add_lt,div_mul_eq_mul_div,div_lt_iff₀ z]
  nlinarith only [mul_lt_mul_of_pos_right a.free (add_pos one_pos a.reserve),sq_nonneg r]

theorem small_shift {β : ℝ} (hb : 0 < β) (k : β*(1+r)+6*r < 1)
    (G : Matrix I I ℂ) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ β * exp (-(S*c)) * ‖G‖ + β*(1+r) + 6*r < 1 := by
  have e : Tendsto (fun S : ℝ => exp (-(S*c))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const hc))
  have v := ((((e.const_mul β).mul_const ‖G‖).add_const (β*(1+r))).add_const (6*r))
  simp only [mul_zero,zero_mul,zero_add] at v
  exact ((eventually_gt_atTop (0:ℝ)).and (v.eventually (gt_mem_nhds k))).exists

theorem total_bound {β S : ℝ} {G H : Matrix I I ℂ}
    (hb : 0 < β) (hg : 0 ≤ G) (hh : H ≤ (1+r) • (1 : Matrix I I ℂ))
    (k : β * exp (-(S*c)) * ‖G‖ + β*(1+r) + 6*r < 1) :
    (r+r+r+r+r+r) • (1 : Matrix I I ℂ) ≤ 1 -
      ((β * exp (-(S*c))) • G + β • H) := by
  rw [le_sub_iff_add_le]
  have x := smul_le_smul_of_nonneg_left (small_order hg.posSemidef.isHermitian (le_refl _))
    (mul_pos hb (exp_pos (-(S*c)))).le
  have y := smul_le_smul_of_nonneg_left hh hb.le
  refine (add_le_add le_rfl (add_le_add x y)).trans ?_
  rw [smul_smul,smul_smul,← add_smul,← add_smul]
  have b : r+r+r+r+r+r+(β*exp (-(S*c))*‖G‖+β*(1+r)) ≤ 1 := by linarith only [k]
  simpa only [one_smul] using smul_le_smul_of_nonneg_right b
    (zero_le_one : (0:Matrix I I ℂ) ≤ 1)

theorem reset_response (pr : Probe X Y E p q) (hv : V.PosSemidef) (tv : V.trace = 1)
    (tx : X.trace = 1) (ty : Y.trace = 1) (m : between p q (1+r) 1 c)
    {β : ℝ} (hb : 0 < β) :
    Piece X Y (β • response E p q 1 c) (β • V) ((β*c) • V) := by
  obtain ⟨x,y⟩ := response_trace pr tx ty 1 c
  have t := (Piece.reset (X:=X) (Y:=Y) (response_pos pr m).1.posSemidef hv tv).smul hb.le
  rwa [x,y,real_cast,real_cast,one_smul,smul_smul] at t

end SlopeSufficiency
