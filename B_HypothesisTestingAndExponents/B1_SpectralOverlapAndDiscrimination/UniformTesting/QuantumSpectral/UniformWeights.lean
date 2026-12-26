import QuantumSpectral.SliceScale
import QuantumSpectral.IID

/-! Quantitative stability under simultaneous changes of both real weights.
The estimates allow a zero limiting root and need no commutation. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S R : Set (Space m)}
    (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
include ks kr ns nr hs hr

theorem block_weights_mono {d r d' r' : ℝ} (hd : d ≤ d') (ht : r ≤ r') (n : ℕ) :
    blockLoss S R d r n ≤ blockLoss S R d' r' n := by
  have ps := positive_left (rootAt d '' S) n
  have pr := positive_right (rootAt r '' R) n
  rw [left_root_psd S hs] at ps
  rw [right_root_psd R hr] at pr
  obtain ⟨T,he,h⟩ := block_optimal_psd ks kr ns nr hs hr d' r' n
  refine Allows.loss_le ps pr (ns.image _) (nr.image _) ⟨T,he,?_⟩
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
  refine le_trans ?_ (h _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩)
  simp only [risk,scale,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)))
      (trace_pair (iid_positive (hs X hX) n) he.2))
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))
      (trace_pair (iid_positive (hr Y hY) n) he.1))

theorem root_weights_bound (d r d' r' : ℝ) (n : ℕ) (hn : 0 < n) :
    (blockLoss S R d' r' n)^(1/(n:ℝ)) ≤
      Real.exp (max (d'-d) (r'-r)) * (blockLoss S R d r n)^(1/(n:ℝ)) := by
  let a := max (d'-d) (r'-r)
  have h := block_weights_mono ks kr ns nr hs hr
    (show d' ≤ d+a by linarith [show d'-d ≤ a from le_max_left _ _])
    (show r' ≤ r+a by linarith [show r'-r ≤ a from le_max_right _ _]) n
  rw [shift_block_loss_psd ks kr ns nr hs hr,scale, Real.exp_nat_mul] at h
  have k := Real.rpow_le_rpow (blockLoss_nonneg_psd ks kr ns nr hs hr d' r' n)
    h (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (blockLoss_nonneg_psd ks kr ns nr hs hr d r n),
    Real.pow_rpow_inv_natCast (Real.exp_pos _).le hn.ne'] at k
  rw [one_div]
  exact k

private theorem transfer_root_weights {d r p q : ℕ → ℝ} {a : ℝ}
    (hd : Tendsto (fun n => p n - d n) atTop (𝓝 0))
    (hr' : Tendsto (fun n => q n - r n) atTop (𝓝 0))
    (lim : Tendsto (fun n : ℕ => (blockLoss S R (d n) (r n) n)^(1/(n:ℝ))) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (blockLoss S R (p n) (q n) n)^(1/(n:ℝ))) atTop (𝓝 a) := by
  have up := (hd.max hr').rexp.mul lim
  have low := lim.div (hd.neg.max hr'.neg).rexp (Real.exp_pos _).ne'
  simp only [max_self,neg_zero,Real.exp_zero,one_mul,div_one,neg_sub] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Pi.div_apply,div_le_iff₀' (Real.exp_pos _)]
    exact root_weights_bound ks kr ns nr hs hr (p n) (q n) (d n) (r n) n hn
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact root_weights_bound ks kr ns nr hs hr (d n) (r n) (p n) (q n) n hn

/-- Only the differences must vanish. Even unbounded weight sequences
may be compared in this way. -/
theorem root_weights_equiv {d r p q : ℕ → ℝ}
    (hd : Tendsto (fun n => p n - d n) atTop (𝓝 0))
    (hr' : Tendsto (fun n => q n - r n) atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss S R (d n) (r n) n)^(1/(n:ℝ))) atTop (𝓝 a) ↔
    Tendsto (fun n : ℕ => (blockLoss S R (p n) (q n) n)^(1/(n:ℝ))) atTop (𝓝 a) := by
  have dr := hd.neg
  have rr := hr'.neg
  simp only [neg_zero,neg_sub] at dr rr
  exact ⟨transfer_root_weights ks kr ns nr hs hr hd hr',
    transfer_root_weights ks kr ns nr hs hr dr rr⟩

theorem root_limits_bound {d r d' r' u v : ℝ}
    (lim : Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u))
    (lim' : Tendsto (fun n : ℕ => (blockLoss S R d' r' n)^(1/(n:ℝ))) atTop (𝓝 v)) :
    v ≤ Real.exp (max (d'-d) (r'-r)) * u := by
  refine le_of_tendsto_of_tendsto lim' (lim.const_mul _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact root_weights_bound ks kr ns nr hs hr d r d' r' n hn

theorem root_limits_log {d r d' r' u v : ℝ}
    (lim : Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u))
    (lim' : Tendsto (fun n : ℕ => (blockLoss S R d' r' n)^(1/(n:ℝ))) atTop (𝓝 v)) :
    (u = 0 ∧ v = 0) ∨ (0 < u ∧ 0 < v ∧
      min (d'-d) (r'-r) ≤ Real.log v - Real.log u ∧
      Real.log v - Real.log u ≤ max (d'-d) (r'-r)) := by
  have uf := root_limits_bound ks kr ns nr hs hr lim lim'
  have vf := root_limits_bound ks kr ns nr hs hr lim' lim
  have nu : 0 ≤ u := ge_of_tendsto lim (Eventually.of_forall fun n =>
    Real.rpow_nonneg (blockLoss_nonneg_psd ks kr ns nr hs hr d r n) _)
  have nv : 0 ≤ v := ge_of_tendsto lim' (Eventually.of_forall fun n =>
    Real.rpow_nonneg (blockLoss_nonneg_psd ks kr ns nr hs hr d' r' n) _)
  rcases nu.eq_or_lt with eq|pu
  · rw [← eq,mul_zero] at uf
    exact .inl ⟨eq.symm,le_antisymm uf nv⟩
  have pv := pos_of_mul_pos_right (pu.trans_le vf) (Real.exp_pos _).le
  have h := Real.log_le_log pv uf
  have k := Real.log_le_log pu vf
  rw [Real.log_mul (Real.exp_pos _).ne' pu.ne',Real.log_exp] at h
  rw [Real.log_mul (Real.exp_pos _).ne' pv.ne',Real.log_exp] at k
  have e : max (d-d') (r-r') = -min (d'-d) (r'-r) := by
    rcases le_total (d'-d) (r'-r) with h'|h'
    · rw [min_eq_left h',max_eq_left (by linarith : r-r' ≤ d-d'),neg_sub]
    · rw [min_eq_right h',max_eq_right (by linarith : d-d' ≤ r-r'),neg_sub]
  rw [e] at k
  exact .inr ⟨pu,pv,by linarith,by linarith⟩

end QuantumSpectral

#print axioms QuantumSpectral.block_weights_mono
#print axioms QuantumSpectral.root_weights_bound
#print axioms QuantumSpectral.root_weights_equiv
#print axioms QuantumSpectral.root_limits_bound
#print axioms QuantumSpectral.root_limits_log
