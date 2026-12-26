import UniqueNegative

noncomputable section
namespace SingleSign
open Matrix QCert Real JointLift Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

theorem shift_stat (s t : ℝ) (X : Sq D) {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s (exp (-s*t/2) • X) T =
      exp ((-s*t)*((1-s)⁻¹)) * statistic s X T := by
  have h := ht.mul_mul_conjTranspose_same ((1 : Sq I) ⊗ₖ X)
  rw [statistic, kronecker_smul, conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← exp_add, add_halves,
    powSum_scale h (exp_pos _).le, rpow_def_of_pos (exp_pos _), log_exp]
  rfl

theorem choose_rest {s δ c : ℝ} (hs : 0 < s) (hu : s < 1) (hd : 0 < δ) (hc : 0 < c) :
    ∃ b : ℝ, exp ((-s*δ)*((1-s)⁻¹)) + exp ((-s*b)*((1-s)⁻¹))*c ≤ 1 := by
  let r := (-s) * ((1-s)⁻¹)
  have hr : r < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (inv_pos.mpr (sub_pos.mpr hu))
  let x := exp ((-s*δ)*((1-s)⁻¹))
  have hx : x < 1 := exp_lt_one_iff.mpr (by
    rw [mul_right_comm]
    exact mul_neg_of_neg_of_pos hr hd)
  refine ⟨log ((1-x)/c) / r, ?_⟩
  have eq : -s * (log ((1-x)/c) / r) * (1-s)⁻¹ = log ((1-x)/c) := by
    rw [mul_right_comm, mul_div_cancel₀ _ hr.ne]
  rw [eq, exp_log (div_pos (sub_pos.mpr hx) hc), div_mul_cancel₀ _ hc.ne']
  exact (add_sub_cancel x 1).le

theorem remove_rest {X Y B c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, X ≤ Y + exp (B + t*c)) : X ≤ Y := by
  have e := ge_of_tendsto ((tendsto_const_nhds (x := Y)).add (exp_vanish B hc))
    (Eventually.of_forall h)
  simpa using e

theorem remove_margin {X Y : ℝ} (h : ∀ δ : ℝ, 0 < δ → X ≤ exp δ * Y) : X ≤ Y := by
  have lim : Tendsto (fun δ : ℝ => exp δ * Y) (𝓝[>] 0) (𝓝 Y) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (Real.continuous_exp.tendsto 0).mul_const Y
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact h δ hd

end SingleSign
#print axioms SingleSign.shift_stat
#print axioms SingleSign.choose_rest
#print axioms SingleSign.remove_rest
#print axioms SingleSign.remove_margin
