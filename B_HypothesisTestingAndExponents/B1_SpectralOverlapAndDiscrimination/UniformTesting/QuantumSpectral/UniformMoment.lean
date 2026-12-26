import QuantumSpectral.DirectFormula
import QuantumSpectral.UniformPair
import QuantumSpectral.SliceRootRates

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {X Y : Space m}

theorem family_limit_lt_iff {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (d r : ℝ) {v : ℝ} (lim : Tendsto (fun n : ℕ =>
      (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop (𝓝 v))
    {u : ℝ} (hu : 0 < u) :
    v < u ↔ (↑(d + - Real.log u) : EReal) < compactRate X Y false (r + - Real.log u) := by
  have hp := Real.sqrt_pos.mpr hu
  have h := (limsup_iff_lossBound_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hp).trans
    (scale_lossBound_psd kx ky (range_nonempty X) (range_nonempty Y)
      (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hp)
  have e : 2 * Real.log (Real.sqrt u) = Real.log u := by
    rw [Real.log_sqrt hu.le]
    ring
  rw [lim.limsup_eq, Real.sq_sqrt hu.le, e] at h
  exact h.trans (direct_loss_psd kx ky hx hy _ _).symm

theorem pair_limit_lt_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (d r : ℝ) {v : ℝ} (lim : Tendsto (fun n : ℕ =>
      (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v))
    (u : ℝ) :
    v < u ↔ ∃ t ∈ Ioo (0:ℝ) 1,
      Real.exp (t*d+(1-t)*r) * (matPosRpow X t * matPosRpow Y (1-t)).trace.re < u := by
  by_cases hu : 0 < u
  · have h := family_limit_lt_iff (finite_range (fun _ : Unit => X)).isCompact
      (finite_range (fun _ : Unit => Y)).isCompact (fun _ => hx) (fun _ => hy) d r
      (v := v) (by simpa only [Set.range_const] using lim) hu
    rw [compact_finite] at h
    change v < u ↔ (↑(d + - Real.log u) : EReal) <
      pairRate (matTensorPow X) (matTensorPow Y) false (r + - Real.log u) at h
    rw [pair_formula hx hy,hoeffding] at h
    simp only [lt_iSup_iff,exists_prop] at h
    refine h.trans (exists_congr fun t => and_congr_right fun ht => ?_)
    rw [valueAt_iff _ _ _ _ ht.1]
    have e : t * (d + - Real.log u) + (1-t) * (r + - Real.log u) =
        t*d+(1-t)*r + - Real.log u := by ring
    rw [e, Real.exp_add,Real.exp_neg,Real.exp_log hu,
      mul_right_comm,← div_eq_mul_inv, div_lt_one hu]
  · have hv : 0 ≤ v := by
      obtain ⟨w,hw,hw'⟩ := pair_root_exists hx hy d r
      rwa [tendsto_nhds_unique lim hw']
    constructor
    · intro h
      exact (hu (hv.trans_lt h)).elim
    · rintro ⟨t,_,h⟩
      obtain ⟨E,F,e⟩ := trace_moment hx hy
      rw [← e] at h
      have nn : 0 ≤ moment (leftMass E F) (rightMass E F) t := by
        exact Finset.sum_nonneg fun i _ => by unfold atomValue; split <;> positivity
      exact (hu ((mul_nonneg (Real.exp_pos _).le nn).trans_lt h)).elim

end QuantumSpectral

#print axioms QuantumSpectral.family_limit_lt_iff
#print axioms QuantumSpectral.pair_limit_lt_iff
