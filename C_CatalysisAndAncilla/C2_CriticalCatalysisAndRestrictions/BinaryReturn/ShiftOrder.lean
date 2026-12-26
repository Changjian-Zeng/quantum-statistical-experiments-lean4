import ShiftLimit

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


theorem order_piece (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hr : 0 ≤ r) (h : r • X ≤ Y) (a b c d : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (z : a ≤ b*c+d) :
    r • (a • X) ≤ b • (c • Y) + (r*d) • X := by
  have e := smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right z hx.nonneg) hr
  rw [add_smul,smul_add,smul_smul r d,smul_comm r (b*c)] at e
  rw [smul_smul b c]
  exact e.trans (add_le_add (smul_le_smul_of_nonneg_left h (mul_nonneg hb hc)) le_rfl)

theorem shifted_order (m : Instrument I O)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1)
    (hr : 0 ≤ r) (h : r • X ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : ∀ x : ℝ, exp (s*x) ≤ a*exp (t*x)+b) :
    r • m.shifted X s ≤ a • m.shifted Y t + (r*b) • (1 : Matrix O O ℂ) := by
  have c : (m.shifted X 0).trace.re ≤ 1 := by simp [m.trace_formula X tx]
  have u := trace_bound (shifted_pos m hx 0) c
  rw [one_smul] at u
  refine le_trans ?_ (add_le_add le_rfl (smul_le_smul_of_nonneg_left u (mul_nonneg hr hb)))
  simp only [Instrument.shifted,zero_mul,exp_zero,one_smul,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => order_piece
    (hx.mul_mul_conjTranspose_same (m.K j)) (hy.mul_mul_conjTranspose_same (m.K j))
    hr ?_ _ _ _ _ ha (exp_pos _).le (z _)
  have q := ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same (m.K j)).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_nonneg] at q

theorem slope_order (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1)
    (hr : 0 ≤ r) (h : r • X ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : ∀ x : ℝ, exp (s*x) ≤ a*exp (t*x)+b)
    {M : ℝ → Instrument I O}
    (l : Tendsto (fun δ => (M δ).shifted X s) (𝓝[>] 0) (𝓝 U))
    (k : Tendsto (fun δ => (M δ).shifted Y t) (𝓝[>] 0) (𝓝 V)) :
    r • U ≤ a • V + (r*b) • (1 : Matrix O O ℂ) := by
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=r)).smul l)
    (((tendsto_const_nhds (x:=a)).smul k).add_const _)
    (Eventually.of_forall fun δ => shifted_order (M δ) hx hy tx hr h ha hb z)

theorem decay_order (r : ℝ) (U V : Matrix O O ℂ)
    (u : ∀ z : ℝ, 0 < z → ∀ N : ℕ, r • U ≤ exp z • V +
      (r * exp (-(N:ℝ)*z)) • (1 : Matrix O O ℂ)) : r • U ≤ V := by
  have p : Tendsto (fun z => exp z • V) (𝓝[>] (0:ℝ)) (𝓝 V) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun z => exp z • V) by
      fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  apply ge_of_tendsto p
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h : 0 < z := hz
  have k : Tendsto (fun N : ℕ => exp (-(N:ℝ)*z)) atTop (𝓝 0) := by
    simpa [← exp_nat_mul,neg_mul,mul_neg] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-z)).le
        (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  have v := (tendsto_const_nhds (x:=exp z • V)).add
    ((k.const_mul r).smul (tendsto_const_nhds (x:=(1:Matrix O O ℂ))))
  rw [mul_zero,zero_smul,add_zero] at v
  exact ge_of_tendsto v (Eventually.of_forall (u z h))

theorem weak_ratio (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (g : ∀ s, WeakAt X Y U V V s) : Ratio X Y U V := by
  constructor
  · intro r hr h
    apply decay_order
    intro z hz N
    obtain ⟨M,_,l,k,_⟩ := weak_approx tx ty (g (-(N:ℝ)))
    refine slope_order hx hy tx hr h (exp_pos _).le (exp_pos _).le ?_ l k
    intro x
    by_cases a : x ≤ z
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [← exp_add,exp_le_exp]
      linarith
    apply le_add_of_nonneg_of_le (by positivity)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge a) (by simp))
  intro r hr h
  apply decay_order
  intro z hz N
  obtain ⟨M,_,l,k,_⟩ := weak_approx tx ty (g ((N:ℝ)+1))
  rw [add_sub_cancel_right] at k
  refine slope_order hy hx ty hr h (exp_pos _).le (exp_pos _).le ?_ k l
  intro x
  by_cases a : -z ≤ x
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [← exp_add,exp_le_exp]
    linarith
  apply le_add_of_nonneg_of_le (by positivity)
  rw [exp_le_exp,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge a) (by positivity)

end SlopeSufficiency
